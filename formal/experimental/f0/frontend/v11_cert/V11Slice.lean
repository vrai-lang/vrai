import V11Fast
import V11FastC
import V11Cert

/-!
# Sliced proofs

A state table is one tree, named piece by piece, so that files can share it. A slice is the
part of the table under one path: a contiguous run of states. Each slice is proved in its own
file. `Covered.node` joins two neighbours and the state between them, and only such joins reach
the statement about the whole table, so a missing, repeated or misplaced slice does not
typecheck.

The commands below only write terms. The kernel checks every one of them.
-/

namespace F0.V11.Fast
open Lean Elab Command

theorem Covered.node {p all l v r} (a : Covered p all l) (b : Stepped p all v)
    (c : Covered p all r) : Covered p all (.node l v r) := by
  intro w m
  rcases m with m | rfl | m
  · exact a w m
  · exact b
  · exact c w m

partial def Slots.quote : Slots → Expr
  | .leaf => mkConst ``Slots.leaf
  | .node l ns r => mkApp3 (mkConst ``Slots.node) l.quote (toExpr ns) r.quote

instance : ToExpr Slots := ⟨Slots.quote, mkConst ``Slots⟩

/-- States checked by one kernel theorem. Small theorems keep the kernel's caches small. -/
def grain : Nat := 7

/-- `t_01` is the subtree at path `01`, `v_01` the state at its root, `c_01` the proof that it
is covered and `s_01` the proof about its root alone. -/
def piece (kind at_ : String) : Name := .mkSimple (kind ++ "_" ++ at_)

/-- What the commands need to know about a kind of table: how to write one node, and which
theorems turn a computed check into a proof. -/
structure Kind where
  /-- The namespace of `Covered`, `Covered.node`, `covered` and `cover`. -/
  space : Name
  tree : Name
  /-- What a node holds for a state: names for its parts, and the type and value of each. -/
  names : List String
  parts : V → Except String (List (Expr × Expr))
  /-- The claim about one node, its check, and the theorem from one to the other. -/
  claim : Name
  check : Name
  sound : Name
  /-- What precedes the table itself in the arguments of all of these. -/
  context : List Expr
  /-- Maximum states in one reduction, independent of how the files are partitioned. -/
  batch : Nat := grain

def states : Kind where
  space := `F0.V11.Fast
  tree := ``Tree
  names := ["v"]
  parts v := pure [(mkConst ``V, v.quote)]
  claim := ``Stepped
  check := ``step
  sound := ``step_sound
  context := [mkConst `program]

/-- The same table under constraints. The environment has `context` in place of `program`. -/
def bounded : Kind := { states with
  space := `F0.V11.FastC
  claim := ``FastC.Stepped
  check := ``FastC.step
  sound := ``FastC.step_sound
  context := [mkConst `context] }

def Kind.table (k : Kind) (path : String) : CommandElabM Unit := do
  let define (kind at_ : String) (type value : Expr) : CommandElabM Unit :=
    liftCoreM <| addDecl <| .defnDecl { name := piece kind at_, levelParams := [], type, value,
                                        hints := .abbrev, safety := .safe }
  let parts (v : V) := match k.parts v with
    | .ok ps => (pure ps : CommandElabM _)
    | .error e => throwError e
  let node (l : Expr) (ps : List Expr) (r : Expr) : Expr :=
    mkAppN (mkConst (k.tree ++ `node)) (#[l] ++ ps.toArray ++ #[r])
  let rec whole : Tree → CommandElabM Expr
    | .leaf => pure (mkConst (k.tree ++ `leaf))
    | .node l v r => do pure (node (← whole l) ((← parts v).map (·.2)) (← whole r))
  let rec go (at_ : String) (t : Tree) : CommandElabM Unit := do
    let value ← match t with
      | .node l v r => if t.count ≤ k.batch then whole t else do
        go (at_ ++ "0") l
        go (at_ ++ "1") r
        for kind in k.names, (type, value) in ← parts v do define kind at_ type value
        pure (node (mkConst (piece "t" (at_ ++ "0"))) (k.names.map fun x => mkConst (piece x at_))
          (mkConst (piece "t" (at_ ++ "1"))))
      | .leaf => whole t
    define "t" at_ (mkConst k.tree) value
  go "" (build (← certificate path).states)

/-- `table "cert.json"` defines `t_`, the whole tree, over pieces of at most `grain` states. -/
elab "table " path:str : command => states.table path.getString

/-- Constrained steps can check the full invariant on each excluded successor.
Keep those reductions in separate declarations so the kernel can release its
cache between states. The same tree and file boundaries still apply. -/
def perState : Kind := { bounded with batch := 1 }

elab "tablec " path:str : command => perState.table path.getString

/-- Hints for one slice: a list of slots for each state in order, and then, for every slice
but the last, the slots of the state that separates it from the next. -/
structure Hints where
  count : Nat
  slots : List (List Nat)
  after : Option (List Nat)
  deriving FromJson, ToJson

def readHints (path : String) : IO Hints := do
  match Json.parse (← IO.FS.readFile path) >>= fromJson? with
  | .ok h => pure h
  | .error e => throw (.userError s!"{path}: {e}")

/-- Lay consecutive hints out in the shape that `build` gives to `n` states. -/
partial def shape : Nat → StateT (List (List Nat)) (Except String) Slots
  | 0 => pure .leaf
  | n => do
    let l ← shape (n / 2)
    let ns :: rest ← get | throw "too few slots"
    set rest
    pure (.node l ns (← shape (n - n / 2 - 1)))

/-- The inner node between the slice at `at_` and the next slice of the same depth. -/
def separator (at_ : String) : Option String :=
  match at_.toList.reverse.dropWhile (· == '1') with
  | [] => none
  | _ :: rest => some (.ofList rest.reverse)

private def isTrue (e : Expr) : Expr := mkApp3 (mkConst ``Eq [1]) (mkConst ``Bool) e (mkConst ``true)

/-- `Eq.refl` for `e = true`. Whether it holds is left to the kernel's check of the theorem. -/
private def reduces (e : Expr) : Expr :=
  mkApp2 (mkConst ``id [0]) (isTrue e) (mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Bool) (mkConst ``true))

def Kind.slice (k : Kind) (path at_ : String) : CommandElabM Unit := do
  let hints ← readHints path
  let context := k.context.toArray.push (mkConst (piece "t" ""))
  let prove (kind at_ : String) (type value : Expr) : CommandElabM Unit :=
    liftCoreM <| addDecl <| .thmDecl { name := piece kind at_, levelParams := [], type, value }
  let one (at_ : String) (ns : List Nat) : CommandElabM Unit := do
    let here := context ++ (k.names.map fun x => mkConst (piece x at_)).toArray
    let args := here.push (toExpr ns)
    prove "s" at_ (mkAppN (mkConst k.claim) here) <|
      mkAppN (mkConst k.sound) (args.push (reduces (mkAppN (mkConst k.check) args)))
  let rec go (at_ : String) (n : Nat) : StateT (List (List Nat)) CommandElabM Unit := do
    let t := mkConst (piece "t" at_)
    let type := mkAppN (mkConst (k.space ++ `Covered)) (context.push t)
    if n ≤ k.batch then
      match (shape n).run (← get) with
      | .error e => throwError e
      | .ok (s, rest) =>
        set rest
        let args := context ++ #[t, s.quote]
        prove "c" at_ type <| mkAppN (mkConst (k.space ++ `covered))
          (args.push (reduces (mkAppN (mkConst (k.space ++ `cover)) args)))
    else
      go (at_ ++ "0") (n / 2)
      let ns :: rest ← get | throwError "too few slots"
      set rest
      one at_ ns
      go (at_ ++ "1") (n - n / 2 - 1)
      prove "c" at_ type <| mkAppN (mkConst (k.space ++ `Covered.node)) <| context ++
        #[mkConst (piece "t" (at_ ++ "0"))] ++ (k.names.map fun x => mkConst (piece x at_)).toArray ++
        #[mkConst (piece "t" (at_ ++ "1")), mkConst (piece "c" (at_ ++ "0")),
          mkConst (piece "s" at_), mkConst (piece "c" (at_ ++ "1"))]
  let ((), rest) ← (go at_ hints.count).run hints.slots
  unless rest.isEmpty do throwError "{rest.length} slots left over"
  match separator at_, hints.after with
  | some mid, some ns => one mid ns
  | none, none => pure ()
  | _, _ => throwError "a separator is missing or not expected"

/-- `slice "slots.json" "01"` proves `c_01 : Covered program t_ t_01`, and `s_` for the state
that follows the slice. It reads `program`, `t_` and `t_01` from the environment. -/
elab "slice " path:str at_:str : command => states.slice path.getString at_.getString

/-- `slicec` is `slice` for a model with constraints. -/
elab "slicec " path:str at_:str : command => bounded.slice path.getString at_.getString

/-- Replay a slice of a `tablec` one state at a time. -/
elab "slicec_each " path:str at_:str : command => perState.slice path.getString at_.getString

/-- The hints of a whole small table, as one term. -/
elab "slots% " path:str : term => do
  let hints ← readHints path.getString
  match (shape hints.count).run hints.slots with
  | .ok (s, []) => return s.quote
  | .ok _ => throwError "slots left over"
  | .error e => throwError e

/-- One state of a certificate, by its position. -/
elab "states% " path:str at_:num : term => do
  let some v := (← certificate path.getString).states[at_.getNat]? | throwError "no such state"
  return toExpr v

/-- Slots for the initial states. -/
elab "starts% " path:str : term => do
  match Json.parse (← IO.FS.readFile path.getString) >>= fromJson? (α := List Nat) with
  | .ok ns => return toExpr ns
  | .error e => throwError "{path.getString}: {e}"

end F0.V11.Fast
