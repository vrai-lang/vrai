import V11Fast
import V11FastC
import V11Cert
import V11Load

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

/-- Grain for dividing files and for groups of action choices. A file can contain finer proofs. -/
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
  -- Split while both children have multiple states. Each state retains
  -- reductions for its successors, step properties and refinement checks.
  batch := 4

/-- The same table under constraints. The environment has `context` in place of `program`. -/
def bounded : Kind := { states with
  space := `F0.V11.FastC
  claim := ``FastC.Stepped
  check := ``FastC.step
  sound := ``FastC.step_sound
  context := [mkConst `context]
  batch := grain }

private def Kind.writeTable (k : Kind) (path : String) (stop : String → Tree → Bool)
    (piece : String → String → Name) : CommandElabM Unit := do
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
      | .node l v r => if stop at_ t then whole t else do
        go (at_ ++ "0") l
        go (at_ ++ "1") r
        for kind in k.names, (type, value) in ← parts v do define kind at_ type value
        pure (node (mkConst (piece "t" (at_ ++ "0"))) (k.names.map fun x => mkConst (piece x at_))
          (mkConst (piece "t" (at_ ++ "1"))))
      | .leaf => whole t
    define "t" at_ (mkConst k.tree) value
  go "" (build (← certificate path).states)

def Kind.table (k : Kind) (path : String) : CommandElabM Unit :=
  k.writeTable path (fun _ t => t.count ≤ k.batch) piece

/-- Name the subtrees and intervening roots of a closure at the depth
chosen by the driver. Read and build the certificate tree only once. -/
elab "closureTable " path:str depth:num : command => do
  let ns ← getCurrNamespace
  states.writeTable path.getString (fun s _ => s.length ≥ depth.getNat)
    (fun kind s => ns ++ .mkSimple (kind ++ s))

/-- `table "cert.json"` defines `t_`, the whole tree, over pieces of at most `states.batch` states. -/
elab "table " path:str : command => states.table path.getString

/-- Constrained steps can check the full invariant on each excluded successor.
Keep those reductions in separate declarations so the kernel can release its
cache between states. The same tree and file boundaries still apply. -/
def perState : Kind := { bounded with batch := 0 }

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
def reduces (e : Expr) : Expr :=
  mkApp2 (mkConst ``id [0]) (isTrue e) (mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Bool) (mkConst ``true))

def proveReduction (name : Name) (e : Expr) : CommandElabM Expr := do
  liftCoreM <| addDecl <| .thmDecl { name, type := isTrue e, value := reduces e, levelParams := [] }
  return mkConst name

/-! A single transition may itself enumerate a large domain. Split runs before
checking the constraints on their targets. All results below are suggestions:
the kernel checks the entire transition against the original program. -/

namespace Branch

open SourceSem (isGap firstIndex)

/-- One unevaluated branch, with exactly the environment and fuel of
the interpreter at the choice. -/
structure Action where
  fuel : Nat
  env : List V
  body : Act
  deriving ToExpr

def execute (p : Prog) (x : Action) := F0.V11.run p x.fuel x.env x.body

/-- Only for a nonempty transition. A possibly deadlocked state takes the
ordinary step check, including its terminal predicate. -/
def check (c : Context) (all : Tree) (v : V) (ns : List Nat) (ws : List V) : Bool :=
  let ps := c.base.slots v
  admitted c none v && (!ws.isEmpty && ((ps.find? isGap).isNone &&
    ((firstIndex (· == .verdict .faults) 0 ps).isNone &&
    ((firstIndex (· == .verdict .fails) 0 ps).isNone && FastC.lands c all (some v) ws ns))))

def next (p : Program) (v : V) : Action := ⟨budget, [], .call p.next [.lit v]⟩

theorem checked {c : Context} {all v ns ws}
    (t : execute c.base.prog (next c.base v) = .done ws false)
    (h : check c all v ns ws = true) : FastC.Stepped c all v := by
  simp only [check, Bool.and_eq_true, Bool.not_eq_true', Option.isNone_iff_eq_none] at h
  obtain ⟨a, ne, gaps, faults, fails, targets⟩ := h
  refine ⟨admitted_iff.mp a, ws, ?_, FastC.lands_all targets⟩
  change c.base.transition v = .done ws false at t
  unfold Program.look
  rw [t]
  simp only [gaps, faults, fails, ne, Bool.and_false, Bool.not_false]
  cases c.base.terminal <;> rfl

/-- Follow the deterministic prefix, stopping before running a choice. -/
def fork (p : Prog) : Nat → List V → Act → Option (List Action)
  | 0, _, _ => none
  | n + 1, env, a =>
    let I := interp p n
    match a with
    | .call f args => match evals (I.ev env) args, nth p.acts f with
      | .ok vs, some b => fork p n (frame vs []) b
      | _, _ => none
    | .let_ e b => match I.ev env e with
      | .ok v => fork p n (v :: env) b
      | _ => none
    | .require e b => match I.ev env e with
      | .ok (.bool true) => fork p n env b
      | _ => none
    | .arms as => some (as.map fun b => ⟨n, env, b⟩)
    | .any d b => match elements (I.ev env d) with
      | .ok xs => some (xs.map fun x => ⟨n, x :: env, b⟩)
      | _ => none
    | _ => none

theorem mapped {α} (p : Prog) (f : α → Action) (xs : List α) :
    runs (fun x => execute p (f x)) xs = runs (execute p) (xs.map f) := by
  induction xs <;> simp_all [runs]

theorem fork_run {p xs} : ∀ {n env a}, fork p n env a = some xs →
    F0.V11.run p n env a = runs (execute p) xs
  | 0, _, _, h => by cases h
  | n + 1, env, a, h => by
    simp only [fork] at h
    split at h
    · split at h <;> try contradiction
      rename_i e f
      rw [← fork_run h]
      simp only [F0.V11.run, interp, runStep, rnCall, e, Run.after, f]
    · split at h <;> try contradiction
      rename_i e
      rw [← fork_run h]
      simp only [F0.V11.run, interp, runStep, e, Run.after]
    · split at h <;> try contradiction
      rename_i e
      rw [← fork_run h]
      simp only [F0.V11.run, interp, runStep, e, onBool]
    · cases h
      rw [← mapped]
      rfl
    · split at h <;> try contradiction
      rename_i e
      cases h
      rw [← mapped]
      simp only [F0.V11.run, interp, runStep, e, Run.after]
      rfl
    · cases h

def group (p : Prog) (xs : List Action) := runs (execute p) xs

theorem split_run {p} {x : Action} {xs ws} (f : fork p x.fuel x.env x.body = some xs)
    (g : group p xs = .done ws false) : execute p x = .done ws false :=
  (fork_run f).trans g

theorem append {p xs ys vs ws} (l : group p xs = .done vs false) (r : group p ys = .done ws false) :
    group p (xs ++ ys) = .done (vs ++ ws) false := by
  unfold group at *
  rw [Loads.runs_append, l, r]
  rfl

theorem cons {p x xs vs ws} (l : execute p x = .done vs false) (r : group p xs = .done ws false) :
    group p (x :: xs) = .done (vs ++ ws) false := by
  unfold group at *
  rw [runs, l, r]
  rfl

/-- A proof of `action = .done states false`. -/
structure Result where
  states : List V
  proof : Expr

def save (name : Name) (action : Expr) (ws : List V) (proof : Expr) : CommandElabM Result := do
  let done := mkApp2 (mkConst ``Run.done) (toExpr ws) (toExpr false)
  let type := mkApp3 (mkConst ``Eq [1]) (mkConst ``Run) action done
  liftCoreM <| addDecl <| .thmDecl { name, type, value := proof, levelParams := [] }
  return ⟨ws, mkConst name⟩

def literal (name : Name) (action : Expr) (result : Run) : CommandElabM Result := do
  let .done ws false := result | throwError "transition does not run cleanly"
  let done := mkApp2 (mkConst ``Run.done) (toExpr ws) (toExpr false)
  save name action ws (mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Run) done)

def prog : Expr := mkApp (mkConst ``Program.prog) (mkApp (mkConst ``Context.base) (mkConst `context))

def blockSize := 64

/-- Quote each alternative with its environment once, at the leaf. The parent
uses the same concatenation for the group and the proof of its outputs. -/
partial def blocks (name : Name) (p : Prog) (xs : List Action) (imports : Option Nat := none) :
    CommandElabM (Expr × Result) := do
  let action := mkApp (mkConst ``group) prog
  -- The kernel checks the imported equation against these exact actions
  -- and outputs in Branch.append, just as it does for a local child.
  if imports == some 0 then
    let .done ws false := group p xs | throwError "transition does not run cleanly"
    return (toExpr xs, ⟨ws, mkConst name⟩)
  -- Alternatives of one choice share the same prefix and environment.
  -- Let the kernel reuse their reductions across a wider block than a
  -- subtree of unrelated states, then release them before the next block.
  if xs.length ≤ blockSize then
    let args := toExpr xs
    return (args, ← literal name (mkApp action args) (group p xs))
  let (ys, zs) := xs.splitAt (xs.length / 2)
  let below := imports.map (· - 1)
  let (left, l) ← blocks (name ++ `left) p ys below
  let (right, r) ← blocks (name ++ `right) p zs below
  let args := mkApp3 (mkConst ``List.append [0]) (mkConst ``Action) left right
  let proof := mkAppN (mkConst ``Branch.append)
    #[prog, left, right, toExpr l.states, toExpr r.states, l.proof, r.proof]
  return (args, ← save name (mkApp action args) (l.states ++ r.states) proof)

/-- A choice whose two children would both be split again. -/
def quarters (xs : List Action) : Bool := xs.length / 2 > blockSize

/-- Prove one grandchild of every wide choice, leaving the joins to the
slice. Smaller choices follow the ordinary proof in the slice itself. -/
partial def prepare (name : Name) (p : Prog) (x : Action) (i : Nat) : CommandElabM Unit := do
  let some xs := fork p x.fuel x.env x.body | return
  if xs.length ≤ grain then
    for y in xs.reverse, j in [0:xs.length] do prepare ((name ++ `item).num j) p y i
  else if quarters xs then
    let mut piece := name ++ `choices
    let mut part := xs
    for bit in [1, 0] do
      let (l, r) := part.splitAt (part.length / 2)
      piece := piece ++ (if i.testBit bit then `right else `left)
      part := if i.testBit bit then r else l
    discard <| blocks piece p part

partial def branch (name : Name) (p : Prog) (x : Action) (prepared := false) : CommandElabM Result := do
  let action := mkApp2 (mkConst ``execute) prog (toExpr x)
  let some xs := fork p x.fuel x.env x.body | return ← literal name action (execute p x)
  let (args, parts) ← if xs.length > grain then
    blocks (name ++ `choices) p xs (if prepared && quarters xs then some 2 else none)
  else do
    let mut tail : List Action := []
    let mut r ← literal (name ++ `empty) (mkApp2 (mkConst ``group) prog (toExpr tail)) (.done [] false)
    for y in xs.reverse, i in [0:xs.length] do
      let l ← branch ((name ++ `item).num i) p y prepared
      let proof := mkAppN (mkConst ``Branch.cons)
        #[prog, toExpr y, toExpr tail, toExpr l.states, toExpr r.states, l.proof, r.proof]
      tail := y :: tail
      r ← save ((name ++ `join).num i) (mkApp2 (mkConst ``group) prog (toExpr tail))
        (l.states ++ r.states) proof
    pure (toExpr xs, r)
  let ty := toTypeExpr (List Action)
  let result := mkApp2 (mkConst ``Option.some [0]) ty args
  let eq := mkApp2 (mkConst ``Eq.refl [1]) (toTypeExpr (Option (List Action))) result
  save name action parts.states <| mkApp6 (mkConst ``split_run)
    prog (toExpr x) args (toExpr parts.states) eq parts.proof

inductive Pass where
  | whole
  | quarter (i : Nat)
  | join

end Branch

def Kind.slice (k : Kind) (path at_ : String) (load : Option (IO Context) := none)
    (wide : Option (Name → Array Expr → List Nat → CommandElabM Expr) := none)
    (plain : Bool := false)
    (pass : Branch.Pass := .whole)
    (child : Option Bool := none) : CommandElabM Unit := do
  let hints ← readHints path
  -- The left child also checks the parent row. The right child keeps
  -- the original separator, including the absence of one at the end.
  let (at_, hints) ← match child with
    | none => pure (at_, hints)
    | some right => do
      unless hints.count == hints.slots.length do throwError "wrong number of slots"
      let (l, mid :: r) := hints.slots.splitAt (hints.count / 2) | throwError "no row to split"
      if right then pure (at_ ++ "1", Hints.mk r.length r hints.after)
      else pure (at_ ++ "0", Hints.mk l.length l (some mid))
  -- Plain closure with at most one target per state can share more reductions.
  -- The hints only choose the cut. Even a zero-length row must pass Fast.step.
  let batch := if plain && hints.slots.all (·.length ≤ 1) then 16 else k.batch
  let context := k.context.toArray.push (mkConst (piece "t" ""))
  let prove (kind at_ : String) (type value : Expr) : CommandElabM Unit := do
    if pass matches .quarter _ then return
    liftCoreM <| addDecl <| .thmDecl { name := piece kind at_, levelParams := [], type, value }
  let source ← match load with
    | some read => do
      if (hints.after.toList ++ hints.slots).any (·.contains 0) then
        pure (some ((← read).base, build (← certificate "cert.json").states))
      else pure none
    | none => pure none
  let one (at_ : String) (ns : List Nat) : CommandElabM Unit := do
    let here := context ++ (k.names.map fun x => mkConst (piece x at_)).toArray
    if let some (p, tree) := source then
      if ns.contains 0 then
        let .node _ v _ := tree.sub (at_.toList.map fun b => if b == '0' then 0 else 1)
          | throwError "no state at {at_}"
        if let .quarter i := pass then
          return ← Branch.prepare (piece "raw" at_) p.prog (Branch.next p v) i
        let r ← Branch.branch (piece "raw" at_) p.prog (Branch.next p v) (pass matches .join)
        let args := here ++ #[toExpr ns, toExpr r.states]
        let good := reduces (mkAppN (mkConst ``Branch.check) args)
        return ← prove "s" at_ (mkAppN (mkConst k.claim) here)
          (mkAppN (mkConst ``Branch.checked) (args ++ #[r.proof, good]))
    if let some split := wide then
      if ns.length > grain then
        return ← prove "s" at_ (mkAppN (mkConst k.claim) here) (← split (piece "targets" at_) here ns)
    let args := here.push (toExpr ns)
    prove "s" at_ (mkAppN (mkConst k.claim) here) <|
      mkAppN (mkConst k.sound) (args.push (reduces (mkAppN (mkConst k.check) args)))
  let rec go (at_ : String) (n : Nat) : StateT (List (List Nat)) CommandElabM Unit := do
    let t := mkConst (piece "t" at_)
    let type := mkAppN (mkConst (k.space ++ `Covered)) (context.push t)
    if n ≤ batch then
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
elab "slice " path:str at_:str : command => states.slice path.getString at_.getString (plain := true)

/-- `slicec` is `slice` for a model with constraints. -/
elab "slicec " path:str at_:str : command => bounded.slice path.getString at_.getString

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
