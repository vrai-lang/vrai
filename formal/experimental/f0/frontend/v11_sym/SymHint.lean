import Lean.Data.UnionFind
import SymRefine
import V11Witness

/-!
# Proposing symbolic certificates

Untrusted. This follows the checkers of `SymCert` and `SymInduct` and makes the choices that they
only look at: where to split, what to ask, which hypothesis a case contradicts and which path shows
that a step is possible. A wrong choice gives a certificate that is refused. No proof may import this
module, and `SymAudit` looks for it.

The state's skeleton comes from its type, and the hint's predicates from the invariants of the model
`hint`, cut into conjuncts and instances. `hint` is the model itself or a copy of it that lists more
invariants. A conjunct that only bounds a linear form becomes a fact of the cube.
-/

namespace F0.V11.Sym.Make
open Lean Surface

/-! ## Writing: a constructor is an array of its place and its arguments -/

class Enc (α : Type) where
  enc : α → Json
export Enc (enc)

instance : Enc Nat := ⟨fun n => .num n⟩
instance : Enc Int := ⟨fun z => .num z⟩
instance : Enc Bool := ⟨.bool⟩
instance : Enc Unit := ⟨fun _ => .num 0⟩
instance : Enc V := ⟨V.toJson⟩
instance {α} [Enc α] : Enc (List α) := ⟨fun xs => .arr (xs.map enc).toArray⟩
instance {α β} [Enc α] [Enc β] : Enc (α × β) := ⟨fun (a, b) => .arr #[enc a, enc b]⟩
instance {α} [Enc α] : Enc (Option α) := ⟨fun | none => .arr #[enc 0] | some a => .arr #[enc 1, enc a]⟩

def at_ (i : Nat) (args : List Json) : Json := .arr (enc i :: args).toArray

instance : Enc Bit := ⟨fun | .lit b => at_ 0 [enc b] | .cell i => at_ 1 [enc i] | .any is => at_ 2 [enc is]⟩

partial def encSv : Sv → Json
  | .val v => at_ 0 [enc v]
  | .cell i => at_ 1 [enc i]
  | .con t as => at_ 2 [enc t, .arr (as.map encSv).toArray]
  | .list xs => at_ 3 [.arr (xs.map encSv).toArray]
  | .lin k ts => at_ 4 [enc k, enc ts]
  | .pick gs xs => at_ 5 [enc gs, .arr (xs.map encSv).toArray]
instance : Enc Sv := ⟨encSv⟩
instance : Enc Atom := ⟨fun a => at_ 0 [enc a.k, enc a.ts]⟩
instance : Enc Dom := ⟨fun
  | .fin vs => at_ 0 [enc vs] | .int => at_ 1 [] | .any => at_ 2 [] | .mark i vs => at_ 3 [enc i, enc vs]⟩
instance : Enc Cube := ⟨fun c => at_ 0 [enc c.doms, enc c.facts]⟩
instance : Enc Table := ⟨fun | .model => at_ 0 [] | .hint => at_ 1 [] | .steps => at_ 2 []⟩
instance : Enc Move := ⟨fun
  | .split i => at_ 0 [enc i] | .ask a => at_ 1 [enc a] | .vacuous i => at_ 2 [enc i]
  | .absurd ws => at_ 3 [enc ws] | .part i j => at_ 4 [enc i, enc j] | .pin i lo n => at_ 5 [enc i, enc lo, enc n]⟩

partial def encCase {α} [Enc α] : Case α → Json
  | .leaf a => at_ 0 [enc a]
  | .move m kids => at_ 1 [enc m, .arr (kids.map encCase).toArray]
instance {α} [Enc α] : Enc (Case α) := ⟨encCase⟩

partial def encTotal : Total → Json
  | .leaf => at_ 0 []
  | .move m kids => at_ 1 [enc m, .arr (kids.map encTotal).toArray]
  | .flip a => at_ 2 [encTotal a]
  | .cond i y n => at_ 3 [encTotal i, encTotal y, encTotal n]
  | .know b i k => at_ 4 [enc b, encTotal i, encTotal k]
  | .each ts => at_ 5 [.arr (ts.map encTotal).toArray]
  | .let_ t => at_ 6 [encTotal t]
  | .call t => at_ 7 [encTotal t]
  | .match_ t => at_ 8 [encTotal t]
instance : Enc Total := ⟨encTotal⟩

partial def encCert {δ} [Enc δ] : Cert δ → Json
  | .move m kids => at_ 0 [enc m, .arr (kids.map encCert).toArray]
  | .arms kids => at_ 1 [.arr (kids.map encCert).toArray]
  | .any kids => at_ 2 [.arr (kids.map encCert).toArray]
  | .fresh k => at_ 3 [encCert k]
  | .maps k => at_ 4 [encCert k]
  | .guard t k => at_ 5 [enc t, encCert k]
  | .off => at_ 6 []
  | .done d => at_ 7 [enc d]
  | .hole i => at_ 8 [enc i]
  | .cover kids => at_ 9 [.arr (kids.map encCert).toArray]
  | .range k => at_ 10 [encCert k]
instance {δ} [Enc δ] : Enc (Cert δ) := ⟨encCert⟩

instance : Enc Why := ⟨fun
  | .case t => at_ 0 [enc t] | .parts t => at_ 1 [enc t] | .hyp i => at_ 2 [enc i]
  | .same i j cs => at_ 3 [enc i, enc j, enc cs]⟩
instance : Enc Frame := ⟨fun r => at_ 0 [enc r.table, enc r.f, enc r.doms, enc r.pat, enc r.tree, enc r.facts, enc r.whole]⟩
instance : Enc Land := ⟨fun
  | .keep ls cs ps => at_ 0 [enc ls, enc cs, enc ps]
  | .drop b l r is => at_ 1 [enc b, enc l, enc r, enc is]
  | .cross ls ts cs ps => at_ 2 [enc ls, enc ts, enc cs, enc ps]
  | .bar ls b l r is => at_ 3 [enc ls, enc b, enc l, enc r, enc is]
  | .rest ls cs bs ps => at_ 4 [enc ls, enc cs, enc bs, enc ps]⟩
instance : Enc Pick := ⟨fun
  | .at i => at_ 0 [enc i] | .map is => at_ 1 [enc is] | .member i => at_ 2 [enc i]
  | .term s => at_ 3 [enc s] | .terms ss => at_ 4 [enc ss] | .within s => at_ 5 [enc s]⟩
instance : Enc Live := ⟨fun | .pick ps => at_ 0 [enc ps] | .terminal w => at_ 1 [enc w]⟩
instance : Enc Own := ⟨fun | .range t => at_ 0 [enc t] | .live t => at_ 1 [enc t] | .inv w => at_ 2 [enc w]⟩
instance : Enc StepCert := ⟨fun t =>
  at_ 0 [enc t.frames, enc t.run, enc t.subs, enc t.own, enc t.ownSubs]⟩
instance : Enc Keep := ⟨fun | .same => at_ 0 [] | .all ts => at_ 1 [enc ts]⟩
instance : Enc EdgeCert := ⟨fun t => at_ 0 [enc t.run, enc t.subs]⟩

partial def encTwo : Two → Json
  | .plain => at_ 0 []
  | .same d t => at_ 1 [enc d, enc t]
  | .apart a b t => at_ 2 [enc a, enc b, enc t]
  | .parts ks => at_ 3 [.arr (ks.map encTwo).toArray]
  | .call k => at_ 4 [encTwo k]
  | .each ks => at_ 5 [.arr (ks.map encTwo).toArray]
instance : Enc Two := ⟨encTwo⟩
instance : Enc Image := ⟨fun p =>
  at_ 0 [enc p.shape, enc p.cube, enc p.next, enc p.nextSubs, enc p.init, enc p.initSubs]⟩
instance : Enc Seen := ⟨fun t => at_ 0 [enc t.two, enc t.cells]⟩
instance : Enc Opened := ⟨fun t => at_ 0 [enc t.two, enc t.cells, enc t.path]⟩
instance : Enc How := ⟨fun | .same => at_ 0 [] | .path ps => at_ 1 [enc ps]⟩
instance : Enc Moved := ⟨fun t => at_ 0 [enc t.two, enc t.cells, enc t.how]⟩
instance : Enc MapCert := ⟨fun t => at_ 0 [enc t.image, enc t.seen, enc t.seenSubs, enc t.opened, enc t.openedSubs,
  enc t.moved, enc t.movedSubs]⟩

instance : Enc Arith := ⟨fun o => at_ (match o with
  | .add => 0 | .sub => 1 | .mul => 2 | .div => 3 | .rem => 4 | .intRem => 5) []⟩
instance : Enc Rel := ⟨fun o => at_ (match o with | .lt => 0 | .le => 1 | .gt => 2 | .ge => 3) []⟩

partial def encTy : Ty → Json
  | .never => at_ 0 [] | .bool => at_ 1 [] | .int => at_ 2 [] | .nat => at_ 3 []
  | .range a b => at_ 4 [enc a, enc b]
  | .bits s w => at_ 5 [enc s, enc w]
  | .rat => at_ 6 [] | .char => at_ 7 [] | .text => at_ 8 []
  | .float w => at_ 9 [enc w]
  | .data d => at_ 10 [enc d]
  | .opt t => at_ 11 [encTy t]
  | .res t e => at_ 12 [encTy t, encTy e]
  | .tuple ts => at_ 13 [.arr (ts.map encTy).toArray]
  | .set t => at_ 14 [encTy t]
  | .seq t => at_ 15 [encTy t]
  | .map k v => at_ 16 [encTy k, encTy v]
instance : Enc Ty := ⟨encTy⟩

partial def encPat : Pat → Json
  | .wild => at_ 0 [] | .bind => at_ 1 [] | .lit v => at_ 2 [enc v]
  | .con i ps => at_ 3 [enc i, .arr (ps.map encPat).toArray]
  | .or ps => at_ 4 [.arr (ps.map encPat).toArray]
instance : Enc Pat := ⟨encPat⟩

instance : Enc Ieee.Op := ⟨fun o => at_ o.ctorIdx (match o with
  | .cast w => [at_ w.ctorIdx []]
  | _ => [])⟩

instance : Enc Op := ⟨fun o => at_ o.ctorIdx (match o with
  | .arith a s w | .wrapping a s w | .saturating a s w => [enc a, enc s, enc w]
  | .neg s w | .cast s w | .bitAnd s w | .bitOr s w | .bitXor s w
  | .shl s w | .shr s w | .wrappingShl s w | .wrappingShr s w => [enc s, enc w]
  | .rel r | .ratRel r => [enc r]
  | .range b => [enc b]
  | .proj i => [enc i]
  | .floatArith a | .ratArith a => [enc a]
  | .float w op => [enc w, enc op]
  | _ => [])⟩

mutual
partial def encCore (e : Core) : Json :=
  let list := fun (es : List Core) => .arr (es.map encCore).toArray
  let _ : Enc Core := ⟨encCore⟩
  at_ e.ctorIdx (match e with
  | .lit v => [enc v]
  | .var i => [enc i]
  | .op o as => [enc o, list as]
  | .con i as | .call i as => [enc i, list as]
  | .list as => [list as]
  | .ite c t e => [encCore c, encCore t, encCore e]
  | .let_ a b | .all a b | .exists_ a b | .choose a b | .collect a b => [encCore a, encCore b]
  | .match_ e arms => [encCore e, enc arms]
  | .store t e => [enc t, encCore e]
  | .enabled a => [encAct a]
  | .unused => [])
partial def encAct (a : Act) : Json :=
  let _ : Enc Core := ⟨encCore⟩
  let _ : Enc Act := ⟨encAct⟩
  at_ a.ctorIdx (match a with
  | .ret e => [encCore e]
  | .require c a | .let_ c a | .any c a => [encCore c, encAct a]
  | .ite c t e => [encCore c, encAct t, encAct e]
  | .arms as => [enc as]
  | .call f as => [enc f, enc as]
  | .bind a b => [encAct a, encAct b]
  | .match_ p e arms => [enc p, encCore e, enc arms]
  | .unused => [])
end
instance : Enc Core := ⟨encCore⟩
instance : Enc Act := ⟨encAct⟩
instance : Enc Prog := ⟨fun p => at_ 0 [enc p.funcs, enc p.acts, enc p.defs]⟩
/-- Without the table of the step properties, which the proof takes from the source. -/
instance : Enc Hint := ⟨fun h => at_ 0 [enc h.shape, enc h.cube, enc h.q, enc h.preds, enc (⟨[], [], []⟩ : Prog),
  enc h.quots]⟩

/-! ## The skeleton of a state -/

private def typed {α} : M α → Except String α
  | .ok a => .ok a
  | .error (.frame w) => .error w
  | .error (.name x) => .error s!"name {x}"
  | .error _ => .error "type"

/-- The declarations of a model and the type of its state, with every part that `Program.state`
leaves out. -/
def stateType (g : Graph) (m : String) : Except String (Env × Ty) := do
  let (plan, _) ← prepare g m
  let .ok (_, items) := SourceSem.entryItems plan.view.graph | throw "unit"
  let .ok model := SourceSem.selectModel m items | throw "selection"
  let es := entriesOf model
  let .ok (_, env) := environment items es | throw "environment"
  let some (e, _) := SourceSem.setting es "init" | throw "init"
  let some (owner, _) := SourceSem.pair e | throw "init"
  let some d := declAt env owner.text | throw "state"
  pure (env, .data d)

/-- Skeleton names follow fields from the root state. Keep the original path for
nested cells and point to the declaration of the field that contains them. -/
private def fieldFailure (g : Graph) (env : Env) (t : Ty) (reason : String) : Option String := do
  let [file] := g.files | none
  let .data d := t | none
  let (owner, .struct fields) ← env.decls[d]? | none
  let rest ← reason.dropPrefix? "no skeleton for s."
  let field ← fields.find? (fun f => f.name.text == (rest.takeWhile fun c => c != '.' && c != '[').toString)
  return s!"{reason}, field {owner}.{field.name.text} at {file.path} byte {field.span.lo}"

/-- Candidate values by field position for types that cannot be listed.
The shape is still an invariant to prove at every start and successor. -/
abbrev Domains := List (List Nat × List V)

/-- Every choice of one element from each list. -/
def choices {α} : List (List α) → List (List α)
  | [] => [[]]
  | xs :: rest => xs.flatMap fun x => (choices rest).map (x :: ·)

/-- All values of a type, or a proposed domain if a constructor payload may use an
integer interval. A set still needs its exact universe. -/
partial def valuesOf (env : Env) (cap : Nat) (t : Ty) (payload : Bool := false) : Option (List V) := do
  let some_ := fun (vs : List V) => if vs.length ≤ cap then some vs else none
  let row := fun (i : Nat) (ts : List Ty) => do
    let xss ← ts.mapM fun u => valuesOf env cap u payload
    if xss.foldl (fun n xs => n * xs.length) 1 ≤ cap then some ((choices xss).map (V.con i)) else none
  match t with
  | .bool => some_ [.bool false, .bool true]
  | .int => do
    guard payload
    -- Guess the interval spanned by zero and the model's integer constants.
    -- This is a candidate invariant. Every start and kept successor must fit it.
    let ns := env.consts.filterMap fun
      | (_, .int, .int n) => some n
      | _ => none
    guard (!ns.isEmpty)
    valuesOf env cap (.range (ns.foldl min 0) (ns.foldl max 0)) false
  | .range a b => if b - a + 1 ≤ cap then
      some ((List.range (b - a + 1).toNat).map fun (k : Nat) => .int (a + k)) else none
  | .opt t => do some_ (.con 0 [] :: (← valuesOf env cap t payload).map fun v => .con 1 [v])
  | .tuple ts => row 0 ts
  | .data d => do
    let rows ← (typed (signature env d)).toOption
    some_ (← rows.zipIdx.mapM fun (fs, i) => row i (fs.map (·.2))).flatten
  | .set t => do
    let vs ← valuesOf env cap t false
    if 2 ^ vs.length ≤ cap then some ((subsets vs).map id) else none
  | _ => none

/-- Candidate values from all set constants of the exact element type. They can
restrict a skeleton, never the source evaluator or the check on a landing. -/
def constantMembers (env : Env) (cap : Nat) (e : Ty) : Option (List V) := do
  let mut keys : List V := []
  for (_, t, v) in env.consts do
    if let (.set u, .list vs) := (t, v) then
      if sameTy depth e u then
        for x in vs do
          keys := F0.V11.insert x keys
          guard (keys.length ≤ cap)
  guard (!keys.isEmpty)
  return keys

/-- A constructor cell can propose an integer interval, or for an option,
the elements of a matching set constant. Bare integers stay symbolic. -/
def cellValues (env : Env) (cap : Nat) (t : Ty) : Option (List V) := do
  let payload := t matches .data _ | .opt _
  if let some vs := valuesOf env cap t payload then return vs
  let .opt e := t | none
  let vs ← constantMembers env (cap - 1) e
  return .con 0 [] :: vs.map fun v => .con 1 [v]

/-- A set of records or tuples can have a membership bit for each row and column even
when a cell cannot list the whole product. With exact domains, take the longest
prefix of fields that fits one axis. Both axes must fit the same cap. -/
def membershipAxes (env : Env) (cap : Nat) (e : Ty) : Option (List (List V) × List (List V)) := do
  let fields ← match e with
    | .tuple ts => some ts
    | .data d => do
      let [fs] ← (typed (signature env d)).toOption | none
      some (fs.map (·.2))
    | _ => none
  let exact := fields.map fun t => valuesOf env cap t
  let domains ← (exact.zip fields).mapM fun (vs, t) => vs <|> constantMembers env cap t
  -- For a proposed universe, choose the split with the smallest wider axis.
  -- This also covers one field, where one axis is a singleton.
  if exact.any Option.isNone then
    guard (domains.all fun vs => !vs.isEmpty)
    let mut left := 1
    let mut right := domains.foldl (fun n vs => n * vs.length) 1
    let mut width := right
    let mut split := 0
    for (vs, i) in domains.zipIdx do
      left := left * vs.length
      right := right / vs.length
      if max left right < width then
        width := max left right
        split := i + 1
    guard (width ≤ cap)
    let (xs, ys) := domains.splitAt split
    return (product xs, product ys)
  let mut rows := 1
  let mut split := 0
  for vs in domains do
    if rows * vs.length > cap then break
    rows := rows * vs.length
    split := split + 1
  let (left, right) := domains.splitAt split
  guard (!left.isEmpty && !right.isEmpty && right.foldl (fun n vs => n * vs.length) 1 ≤ cap)
  return (product left, product right)

/-- The keys of the membership bits. Only the bits, never the product, become cells. -/
def membershipKeys (env : Env) (cap : Nat) (e : Ty) : Option (List V) := do
  if let some vs := valuesOf env cap e then return vs
  if let some (rows, cols) := membershipAxes env cap e then
    return rows.flatMap fun row => cols.map fun col => V.con 0 (row ++ col)
  constantMembers env cap e

/-- In an invariant like `all r { all k { k in self.sent[r] ... } }`, a
single row gets a separate obligation per member. A subset test likewise
checks each member of its left operand against the right. A field path
ends in 0 for the value of a map. -/
private partial def memberReads (state : Nat) : Core → List (List Nat)
  | .op .mem [.var k, .op .get [.op (.proj f) [.var s], .var r]] =>
    if s == state && k < r && r < s then [[f, 0]] else []
  | .op .subset [.op .get [.op (.proj f) [.var s], .var r], rhs] =>
    let rest := memberReads state rhs
    if s == state && r < s then [f, 0] :: rest else rest
  | .ite a b c => memberReads state a ++ memberReads state b ++ memberReads state c
  | .all a b | .exists_ a b | .let_ a b => memberReads state a ++ memberReads (state + 1) b
  | .op _ args | .call _ args => args.flatMap (memberReads state)
  | _ => []

def memberRows (p : Program) : List (List Nat) :=
  p.invariants.flatMap fun f => match nth p.prog.funcs f with
    | some e => memberReads 0 e
    | none => []

structure Skeleton where
  /-- Automatic width for exact sums only. A caller supplying just a cell cap gets that cap. -/
  variantCap : Nat := 0
  byMember : List (List Nat) := []
  observed : Domains := []
  doms : Array Dom := #[]
  facts : Array Atom := #[]
  names : Array String := #[]
  /-- The numbers of the state that have a range: their names without the keys, and the range. -/
  numbers : Array (String × Int × Int) := #[]
  /-- The ranges in a part that is listed or that names the entries of a map or a set. Its values are fixed one by one. -/
  fixed : Array (Int × Int) := #[]
  /-- Those whose values are listed although `span` does not, one bit for each. -/
  single : Nat := 0

/-- The place of a number of the state among `numbers`. All entries of a map have the same one. -/
def numberAt (name : String) (a b : Int) : StateT Skeleton (Except String) Nat := do
  let bare := String.join ((name.splitOn "[").zipIdx.map fun (part, i) =>
    if i == 0 then part else String.intercalate "]" ((part.splitOn "]").drop 1))
  let known := (← get).numbers
  if let some i := known.findIdx? (· == (bare, a, b)) then return i
  modify fun s => { s with numbers := s.numbers.push (bare, a, b) }
  return known.size

/-- The ranges in a type. -/
partial def rangesIn (env : Env) (fuel : Nat) (t : Ty) : List (Int × Int) :=
  match fuel, t with
  | 0, _ => []
  | _, .range a b => [(a, b)]
  | n + 1, .opt t | n + 1, .set t | n + 1, .seq t => rangesIn env n t
  | n + 1, .map k v => rangesIn env n k ++ rangesIn env n v
  | n + 1, .tuple ts => ts.flatMap (rangesIn env n)
  | n + 1, .data d => match typed (signature env d) with
    | .ok rows => rows.flatten.flatMap fun (_, t) => rangesIn env n t
    | .error _ => []
  | _, _ => []

def newCell (d : Dom) (name : String) (facts : Nat → List Atom := fun _ => []) :
    StateT Skeleton (Except String) Sv := do
  let i := (← get).doms.size
  modify fun s => { s with doms := s.doms.push d, facts := s.facts ++ (facts i).toArray, names := s.names.push name }
  pure (.cell i)

/-- A wide range needs one integer cell, with bounds conditional on the row being present. -/
inductive RowDomain where
  | fin (vs : List V)
  | int
  | range (lo hi : Int)

def wideRange (cap : Nat) : Ty → Option (Int × Int)
  | .range a b => if b - a + 1 > cap then some (a, b) else none
  | _ => none

/-- A row field has one cell, or one per key for a proposed total map. -/
structure RowField where
  name : String
  keys : Option (List V)
  dom : RowDomain

/-- An empty collection has no sample element. Derive a row from its type.
For sets, keep membership bits for ordinary finite products. Use rows only
when a numeric field or a map prevents enumerating the keys. -/
def rowFields (env : Env) (cap : Nat) (e : Ty) (isSet : Bool) : Option (List RowField) := do
  let fields ← match e with
    | .tuple ts => some (ts.zipIdx.map fun (t, i) => (toString i, t))
    | .data d => do
      let [fs] ← (typed (signature env d)).toOption | none
      some fs
    | _ => none
  guard (!fields.isEmpty)
  if isSet then guard (fields.any fun (_, t) => (t matches .map .. | .int) || (wideRange cap t).isSome)
  fields.mapM fun (name, t) => do
    let (keys, v) ← match t with
      | .map k v => do pure (some (F0.V11.toSet (← valuesOf env cap k)), v)
      | _ => pure (none, t)
    if let some (a, b) := wideRange cap v then return ⟨name, keys, .range a b⟩
    if let .int := v then
      if isSet && env.consts.any (fun | (_, .set .int, _) => true | _ => false) then
        return ⟨name, keys, .fin (← constantMembers env cap v)⟩
      return ⟨name, keys, .int⟩
    let vs ← cellValues env cap v
    guard (!vs.isEmpty)
    return ⟨name, keys, .fin vs⟩

/-- A set constant can name just a few points of a wider axis. Prefer the
declared bounds when every field can be represented in a row. -/
def boundedRows (rows : Option (List RowField)) : Option (List RowField) :=
  rows.filter fun fields => fields.any fun f => f.dom matches .range ..

def variantFields (env : Env) (cap : Nat) (v : Ty) : Option (List (List Ty)) := do
  let variants ← match v with
    | .opt u => some [[], [u]]
    | .data d => do
      let rows ← (typed (signature env d)).toOption
      some (rows.map fun fs => fs.map (·.2))
    | _ => none
  guard (variants.length > 1 && variants.length ≤ cap)
  return variants

/-- Split a sum too large for one map value cell by constructor. Each argument
must still have an exact finite domain within the cell cap. -/
def mapCases (env : Env) (cap : Nat) (v : Ty) : Option (List (List (List V))) := do
  let variants ← variantFields env cap v
  guard (valuesOf env cap v).isNone
  variants.mapM fun ts => ts.mapM fun t => do
    let vs ← valuesOf env cap t
    guard (!vs.isEmpty)
    return vs

/-- Constants in the source need not bound numbers in sequence elements or map keys.
Keep a numeric payload in its own cell, alongside exact finite fields. -/
def slotCases (env : Env) (cap : Nat) (e : Ty) : Option (List (List RowDomain)) := do
  let variants ← variantFields env cap e
  guard (variants.any fun ts => ts.any fun t => (t matches .int) || (wideRange cap t).isSome)
  variants.mapM fun ts => ts.mapM fun t => do
    if let .int := t then return .int
    if let some (a, b) := wideRange cap t then return .range a b
    let vs ← valuesOf env cap t
    guard (!vs.isEmpty)
    return .fin vs

/-- One entry per sample key. The two inequalities force exactly one constructor
to be present for that key, independent of the other keys. -/
def taggedMap (variants : List (List (List V))) (ps : List V) (name : String) :
    StateT Skeleton (Except String) Sv := do
  let mut gs := #[]
  let mut xs := #[]
  for (p, i) in ps.zipIdx do
    let .con 0 [key, _] := p | throw "map entry"
    let mut tags : List Nat := []
    for (args, tag) in variants.zipIdx do
      let atKey := s!"{name}[{i}].{tag}"
      let .cell j ← newCell (.fin [.bool false, .bool true]) atKey | throw "bit"
      tags := j :: tags
      gs := gs.push (Bit.cell j)
      let fields ← args.zipIdx.mapM fun (vs, k) => newCell (.fin vs) s!"{atKey}.{k}"
      xs := xs.push (Sv.con 0 [.val key, .con tag fields])
    -- Substitution collects terms in ascending cell order. Keep that order
    -- here so the identity assignment can discharge both facts directly.
    tags := tags.reverse
    let lower : Atom := ⟨1, tags.map fun j => (-1, j)⟩
    let upper : Atom := ⟨-1, tags.map fun j => (1, j)⟩
    modify fun s => { s with facts := (s.facts.push lower).push upper }
  return .pick gs.toList xs.toList

/-- For a presence bit g and a range a..b, require a*g ≤ x ≤ b*g.
An absent integer slot is seated at zero, even if zero lies outside the range. -/
def slotCell (dom : RowDomain) (g : Nat) (name : String) : StateT Skeleton (Except String) Sv :=
  match dom with
  | .fin vs => newCell (.fin vs) name
  | .int => newCell .int name
  | .range a b => newCell .int name fun i =>
    [⟨0, addTerm a g [(-1, i)]⟩, ⟨0, addTerm (-b) g [(1, i)]⟩]

/-- Each position contributes at most one constructor. Bounding each sum of
tag bits by the previous sum (initially one) also enforces prefix order. -/
def taggedSlots (variants : List (List RowDomain)) (count : Nat) (name : String)
    (entry : String → Sv → StateT Skeleton (Except String) Sv) :
    StateT Skeleton (Except String) Sv := do
  let mut gs := #[]
  let mut xs := #[]
  let mut prev : List Nat := []
  for i in List.range count do
    let mut tags : List Nat := []
    for (args, tag) in variants.zipIdx do
      let label := s!"{name}[{i}].{tag}"
      let .cell j ← newCell (.fin [.bool false, .bool true]) label | throw "bit"
      tags := j :: tags
      gs := gs.push (Bit.cell j)
      let fields ← args.zipIdx.mapM fun (d, k) => slotCell d j s!"{label}.{k}"
      xs := xs.push (← entry label (.con tag fields))
    tags := tags.reverse
    let terms : List (Int × Nat) := prev.map (fun j => (-1, j)) ++ tags.map (fun j => (1, j))
    let bound : Atom := ⟨if prev.isEmpty then -1 else 0, terms⟩
    modify fun s => { s with facts := s.facts.push bound }
    prev := tags
  return .pick gs.toList xs.toList

def rowSlot (fields : List RowField) (g : Nat) (name : String) : StateT Skeleton (Except String) Sv := do
  return .con 0 (← fields.mapM fun f => do
    let field := s!"{name}.{f.name}"
    match f.keys with
    | none => slotCell f.dom g field
    | some ks => return .list (← ks.zipIdx.mapM fun (k, i) => do
        return .con 0 [.val k, ← slotCell f.dom g s!"{field}[{i}]"]))

/-- A term with one cell for each part that can change. Maps with changing keys can use an optional
row per key. A sequence of prefixes can use one finite cell. Sets use membership bits or up to `cap` rows. Sequences
hold up to `seq` elements. Bare integer sequences use 1 to `ints`. A range has its values listed if there are at most `span`, or if its bit in `Skeleton.single` is
set, and is a number with two bounds if not. -/
partial def skeleton (env : Env) (cap span seq ints : Nat) (t : Ty) (sample : V) (name : String)
    (path : List Nat := []) (other : Unit → Option V := fun _ => none) : StateT Skeleton (Except String) Sv := do
  let observed := (← get).observed
  let candidate : Option (List V) := do
    let (_, vs) ← observed.find? (·.1 == path)
    guard (!vs.isEmpty && vs.length ≤ cap)
    return vs
  let fix := fun (t : Ty) =>
    show StateT Skeleton (Except String) Unit from modify fun s => { s with fixed := s.fixed ++ (rangesIn env 8 t).toArray }
  let variantCap := (← get).variantCap
  let exactSum := fun (_ : Unit) => do
    guard (cap < variantCap)
    let .data d := t | none
    let _ :: _ :: _ ← (typed (signature env d)).toOption | none
    -- Do not infer a larger interval for Int payloads from constants.
    valuesOf env variantCap t
  let all := fun (_ : Unit) => match cellValues env cap t with
    | some [v] => pure (.val v)
    | some vs => newCell (.fin vs) name
    | none => match candidate <|> exactSum () with
      | some [v] => pure (.val v)
      | some vs => newCell (.fin vs) name
      | none => throw s!"no skeleton for {name}"
  let flat := fun (_ : Unit) => do
    fix t
    all ()
  let row := fun (ts : List (String × Ty)) (vs : List V) => do
    pure (.con 0 (← (ts.zip vs).zipIdx.mapM fun (((x, t), v), i) => do
      let field := fun (_ : Unit) => do
        let .con 0 ws ← other () | none
        ws[i]?
      skeleton env cap span seq ints t v s!"{name}.{x}" (path ++ [i]) field))
  let bit := fun (what : String) => do
    let .cell i ← newCell (.fin [.bool false, .bool true]) what | throw "bit"
    pure i
  let slots := fun (count : Nat) (slot : Nat → String → StateT Skeleton (Except String) Sv) => do
    let gs ← (List.range count).mapM fun i => bit s!"{name} has {i}"
    -- Present elements form a prefix, in the order of the source list.
    for (i, j) in gs.zip (gs.drop 1) do
      modify fun s => { s with facts := s.facts.push ⟨0, [(-1, i), (1, j)]⟩ }
    return Sv.pick (gs.map Bit.cell) (← gs.zipIdx.mapM fun (g, i) => slot g s!"{name}[{i}]")
  let membership := fun (keys : List V) => do
    let us := F0.V11.toSet keys
    let gs ← us.mapM fun u => bit s!"{u.toJson.compress} in {name}"
    pure (Sv.pick (gs.map Bit.cell) (us.map .val))
  match t, sample with
  | .data d, .con _ vs => match typed (signature env d) with
    | .ok [fs@(_ :: _)] => row fs vs
    | _ => flat ()
  | .tuple ts@(_ :: _), .con _ vs => row (ts.zipIdx.map fun (t, i) => (toString i, t)) vs
  | .map k v, .list ps => do
    fix k
    let entry := fun (p : V) (i : Nat) => do
      let .con _ [key, w] := p | throw "map entry"
      let x ← skeleton env cap span seq ints v w s!"{name}[{i}]" (path ++ [0])
      pure (Sv.con 0 [.val key, x])
    if let some entries := candidate then
      let keys := F0.V11.toSet entries
      let gs ← keys.mapM fun p => bit s!"{p.toJson.compress} present in {name}"
      return .pick (gs.map Bit.cell) (← keys.zipIdx.mapM fun (p, i) => entry p i)
    -- A range choice can size an initial table. Keep the shared prefix
    -- fixed and give only the additional keys presence bits.
    if let (.int, .int) := (k, v) then
      if let some (.list qs) := other () then
        let (short, long) := if ps.length ≤ qs.length then (ps, qs) else (qs, ps)
        let extra := long.length - short.length
        let sameKeys := (short.zip long).all fun
          | (.con 0 [a, _], .con 0 [b, _]) => a.same b
          | _ => false
        if extra > 0 && extra ≤ cap && sameKeys then
          let gs ← (long.drop short.length).mapM fun p => bit s!"{p.toJson.compress} present in {name}"
          let bits := List.replicate short.length (Bit.lit true) ++ gs.map Bit.cell
          return .pick bits (← long.zipIdx.mapM fun (p, i) => entry p i)
    if !ps.isEmpty then
      if let some variants := mapCases env cap v then
        fix v
        return ← taggedMap variants ps name
    -- A bag may gain or lose keys even when the initial sample is nonempty.
    -- A numeric payload can prevent listing the universe of possible keys.
    if let .int := v then
      if ps.length ≤ cap then
        if let some variants := slotCases env cap k then
          return ← taggedSlots variants cap name fun label key => do
            return .con 0 [key, ← newCell .int s!"{label}.value"]
      if ps.isEmpty then
        if let some (a, b) := wideRange cap k then
          -- Use the same row bound as a two-axis membership table. Each
          -- key gets its own presence bit and integer, in canonical order.
          if let some keys := valuesOf env (cap * cap) k then
            let gs ← keys.mapM fun key => bit s!"{key.toJson.compress} present in {name}"
            let xs ← keys.zipIdx.mapM fun (key, i) => do
              pure (Sv.con 0 [.val key, ← newCell .int s!"{name}[{i}]"])
            return .pick (gs.map Bit.cell) xs
          let fields := [RowField.mk "key" none (.range a b), RowField.mk "value" none .int]
          return ← slots cap (rowSlot fields)
        if let some ks := valuesOf env cap k then
          let fields := [RowField.mk "key" none (.fin ks), RowField.mk "value" none .int]
          return ← slots ks.length (rowSlot fields)
    pure (.list (← ps.zipIdx.mapM fun (p, i) => entry p i))
  | .int, _ => newCell .int name
  | .nat, _ => newCell .int name fun i => [⟨0, [(-1, i)]⟩]
  | .range a b, _ => do
    let size := (b - a + 1).toNat
    let place ← numberAt name a b
    if size ≤ cap && (size ≤ span || (← get).single.testBit place) then all () else
      newCell .int name fun i => [⟨a, [(-1, i)]⟩, ⟨-b, [(1, i)]⟩]
  | .set e, _ => do
    fix e
    if let some (a, b) := wideRange cap e then return ← slots cap (slotCell (.range a b))
    let rows := rowFields env cap e true
    if let some fields := boundedRows rows then return ← slots cap (rowSlot fields)
    -- A map update often changes one member of one row. Keep that bit
    -- independent even when the whole row fits in a powerset cell.
    if !(← get).byMember.contains path && (valuesOf env cap t).isSome then return ← flat ()
    if let some us := membershipKeys env cap e then return ← membership us
    if let some fields := rows then return ← slots cap (rowSlot fields)
    let some us := candidate | throw s!"no skeleton for {name}"
    membership us
  | .seq e, _ => do
    fix e
    -- A single word describes all its prefixes. This does not allocate any slots.
    if let some (_, [.list word]) := observed.find? (·.1 == path ++ [0]) then
      if seq < word.length && word.length + 1 ≤ cap then
        return ← newCell (.fin ((List.range (word.length + 1)).map fun n => .list (word.take n))) name
    if seq > 0 then
      if let some (a, b) := wideRange cap e then return ← slots seq (slotCell (.range a b))
      if let some variants := slotCases env cap e then
        return ← taggedSlots variants seq name fun _ x => pure x
    let some_ := match e with
      | .int => if ints == 0 then none else some ((List.range ints).map fun (k : Nat) => V.int (k + 1))
      | _ => cellValues env cap e
    (match seq, some_ with
    | n + 1, some us => slots (n + 1) (slotCell (.fin us))
    | n + 1, none => do
      if let some fields := rowFields env cap e false then return ← slots (n + 1) (rowSlot fields)
      let some us := candidate | throw s!"no skeleton for {name}"
      slots (n + 1) (slotCell (.fin us))
    | 0, _ => flat ())
  | _, _ => flat ()

/-! ## Conjuncts -/

/-- The term under one more binder at `cut`. `none` if it holds an action. -/
partial def lift (k cut : Nat) : Core → Option Core
  | .lit v => some (.lit v)
  | .var i => some (.var (if i < cut then i else i + k))
  | .op o as => .op o <$> as.mapM (lift k cut)
  | .con i as => .con i <$> as.mapM (lift k cut)
  | .list as => .list <$> as.mapM (lift k cut)
  | .ite a b c => do pure (.ite (← lift k cut a) (← lift k cut b) (← lift k cut c))
  | .let_ a b => do pure (.let_ (← lift k cut a) (← lift k (cut + 1) b))
  | .call f as => .call f <$> as.mapM (lift k cut)
  | .all a b => do pure (.all (← lift k cut a) (← lift k (cut + 1) b))
  | .exists_ a b => do pure (.exists_ (← lift k cut a) (← lift k (cut + 1) b))
  | .choose a b => do pure (.choose (← lift k cut a) (← lift k (cut + 1) b))
  | .collect a b => do pure (.collect (← lift k cut a) (← lift k (cut + 1) b))
  | .store t e => .store t <$> lift k cut e
  | _ => none

def yes : Core := .lit (.bool true)
def no : Core := .lit (.bool false)

/-- When preparing predicates, follow the skeleton's prefix facts. If i is
false and -i + j ≤ 0, a Boolean j must also be false. The facts for a
collection are in slot order, so one pass rules out every later slot.
Without a linking fact the other bits stay independent. -/
def probeCases (c : Cube) (i : Nat) : Option (List Cube) := do
  let ds ← c.casesOf i
  return ds.map fun (v, d) =>
    if !(v matches .bool false) then d else
    let (_, d) := c.facts.foldl (init := (i, d)) fun (last, d) fact =>
      match fact.ts with
      | [(a, j), (b, k)] =>
        if j != last || fact.k != 0 || a != -1 || b != 1 then (last, d) else
        match nth d.doms k with
        | some (.fin [.bool false, .bool true]) => (k, d.fix k (.bool false))
        | _ => (last, d)
      | _ => (last, d)
    d

/-- Can this evaluation fault, or is that not known after `left` cases? The second part is what is left. -/
partial def faulty (ev : Cube → Sr) (left : Nat) (c : Cube) : Bool × Nat :=
  if left == 0 then (true, 0) else
  let both := fun (cs : List Cube) => cs.foldl (init := (false, left - 1)) fun (bad, n) c =>
    if bad then (bad, n) else faulty ev n c
  match (ev c).bind (Sv.truth c) with
  | .ok _ => (false, left - 1)
  | .need (.split i) | .need (.mark i _) => match probeCases c i with
    | some ds => both ds
    | none => (true, 0)
  | .need (.ask a) => both [c.know a, c.know a.neg]
  | _ => (true, 0)

/-- Terms whose conjunction is `e`, each closed over the state by `wrap`. The second part of `a && b`
stands alone, unless it can fault where `a` is false. -/
partial def pieces (q : Prog) (c : Cube) (shape : Sv) (wrap : Core → Core) (env : List Sv) (e : Core) :
    List Core :=
  let go := pieces q c shape
  let safe := fun (es : List Core) => es.all fun e => !(faulty (sev q · budget [shape] e) 100000 c).1
  let ev := sev q c 200 env
  match e with
  | .ite a b (.lit (.bool false)) =>
    let alone := go wrap env b
    go wrap env a ++ if safe alone then alone else go (wrap ∘ fun e => .ite a e yes) env b
  | .ite a b (.lit (.bool true)) => go (wrap ∘ fun e => .ite a e yes) env b
  | .ite a (.lit (.bool true)) b => go (wrap ∘ fun e => .ite a yes e) env b
  | .all d b => match sElements c (ev d) with
    | .ok ss => match knowns c ss with
      | some vs => vs.flatMap fun v => go (wrap ∘ .let_ (.lit v)) (.val v :: env) b
      | none => [wrap e]
    -- Give each possible member its own clause. A cell lists the possible
    -- sets, while membership bits already give their ordered universe.
    -- Keep a quantifier that evaluation settles without asking for any bits.
    -- Test membership outside the new binder: d still refers to the enclosing environment.
    | .need _ => Id.run do
      let .ok s := ev d | return [wrap e]
      let members : Option (List V) := do
        if let some (_, vs) := s.setOf c then
          let .need _ := ev e | none
          return vs
        let vs ← s.range c
        let sets ← vs.mapM (fun | V.list xs => some xs | _ => none)
        return F0.V11.toSet sets.flatten
      let some vs := members | return [wrap e]
      return vs.flatMap fun v =>
        go (fun body => wrap (.ite (.op .mem [.lit v, d]) (.let_ (.lit v) body) yes)) (.val v :: env) b
    | .fault => [wrap e]
  | .let_ a b => match ev a with
    | .ok s => go (wrap ∘ .let_ a) (s :: env) b
    | _ => [wrap e]
  | .call f args => match sEvals ev args, nth q.funcs f, args.zipIdx.mapM (fun (a, i) => lift i 0 a) with
    | .ok ss, some b, some args =>
      go (wrap ∘ fun e => args.foldr .let_ e) (sFrame ss env) b
    | _, _, _ => [wrap e]
  -- A range can contribute linear facts even when it cannot be enumerated.
  -- Compare against an exclusive upper endpoint directly, without subtracting one.
  | .op .mem [x, .op (.range inclusive) [lo, hi]] =>
    [wrap (.op (.rel .le) [lo, x]), wrap (.op (.rel (if inclusive then .le else .lt)) [x, hi])]

  -- Constant ranges arrive as lists. Keep finite cells as membership tests,
  -- and require every integer in the interval, including the interior ones.
  | .op .mem [x, .lit (.list (.int lo :: vs))] => Id.run do
    let .ok s := ev x | return [wrap e]
    let some a := s.form c | return [wrap e]
    unless c.wide a && vs.zipIdx.all (fun (v, i) => v.same (.int (lo + i + 1))) do return [wrap e]
    return go wrap env (.op .mem [x, .op (.range true) [.lit (.int lo), .lit (.int (lo + vs.length))]])
  | .op .not [.exists_ d b] => go wrap env (.all d (.op .not [b]))
  | .op .not [.op .not [a]] => go wrap env a
  | .op .not [.ite a (.lit (.bool true)) b] =>
    let alone := go wrap env (.op .not [b])
    go wrap env (.op .not [a]) ++ if safe alone then alone else go (wrap ∘ fun e => .ite a yes e) env (.op .not [b])
  | .lit (.bool true) => []
  | e => [wrap e]

/-- What a term says, if on this skeleton it is a conjunction of bounds on linear forms. -/
partial def bounds (c : Cube) (ev : Cube → Sx Bool) : Option (List Atom) :=
  match ev c with
  | .ok true => some []
  | .need (.ask a) => match ev (c.know a.neg) with
    | .ok false => (a :: ·) <$> bounds (c.know a) ev
    | _ => none
  | _ => none

/-! ## Bounds from the declared predicates

A sum can overflow before its comparison is evaluated. Take only comparisons forced
by the predicate returning true without fault. The kernel still checks every new
bound at initialization and preservation, and every original predicate stays a goal.
-/

private def rejects : Sx Bool → Bool
  | .fault | .ok false => true
  | _ => false

/-- Follow only forced comparisons. If both branches are possible, stop. -/
private partial def forced (ev : Cube → Sx Bool) (c : Cube) : List Atom :=
  match ev c with
  | .need (.ask a) =>
    if rejects (ev (c.know a.neg)) then a :: forced ev (c.know a)
    else if rejects (ev (c.know a)) then a.neg :: forced ev (c.know a.neg)
    else []
  | _ => []

/-- From k + d x + rest ≤ 0 get d x ≤ max(-rest) - k. -/
private def isolate (c : Cube) (d : Int) (i : Nat) (a : Atom) : Option Int := do
  guard (a.ts.contains (d, i))
  let rest := a.ts.filter (·.2 != i)
  let top ← c.overTerms (scaleTerms (-1) rest)
  return top - a.k

/-- Fill only missing sides. In particular, a sum conserved across several
counters can supply a missing lower bound from the other upper bounds. -/
def declaredIntervals (h : Hint) : Hint := Id.run do
  -- For a retained model predicate, hintOf keeps the same program as a prefix of h.q.
  let fs := h.cube.facts ++ h.preds.flatMap fun (t, f) =>
    match t with
    | .model | .hint => forced (fun c => (sev h.q c budget [h.shape] (.call f [.var 0])).bind (Sv.truth c)) h.cube
    | _ => []
  let mut cube := h.cube
  for (dom, i) in h.cube.doms.zipIdx do
    let .int := dom | continue
    for d in [(-1 : Int), 1] do
      if (cube.overTerm d i).isSome then continue
      let some top := (fs.filterMap (isolate cube d i)).min? | continue
      cube := cube.know ⟨-top, [(d, i)]⟩
  return { h with cube }

/-- A second linear pass can now read sums that previously risked overflow. -/
def declaredFacts (h : Hint) : Hint := Id.run do
  let mut cube := (declaredIntervals h).cube
  -- Keep the old predicates so their indices still identify each clause.
  for (t, f) in h.preds do
    if let .steps := t then continue
    let ev := fun c => (sev h.q c budget [h.shape] (.call f [.var 0])).bind (Sv.truth c)
    if let some facts := bounds cube ev then
      cube := { cube with facts := cube.facts ++ facts }
  return { h with cube }

/-! ## Linear facts -/

structure Row where
  k : Int
  ts : List (Int × Nat)
  /-- Only a positive constant row needs its derivation. Share the
  weights of a parent used more than once in that derivation. -/
  weights : Thunk (List Nat)

def Row.join (p q : Row) (i : Nat) : Option Row := do
  let coef := fun (r : Row) => (r.ts.find? (·.2 == i)).map (·.1)
  let a ← coef p
  let b ← coef q
  if a * b ≥ 0 then none else
  let (m, n) := (b.natAbs, a.natAbs)
  let g := Nat.gcd m n
  let (m, n) := (m / g, n / g)
  let s := (Atom.scale m ⟨p.k, p.ts⟩).add (Atom.scale n ⟨q.k, q.ts⟩)
  let (left, right) := (p.weights, q.weights)
  some ⟨s.k, s.ts, ⟨fun _ => List.zipWith (fun x y => m * x + n * y) left.get right.get⟩⟩

/-- For a large system, index bounds by the entire ordered term list.
Keep the original position on ties. A stronger bound takes a new position,
so reversing the surviving rows preserves the elimination order. -/
private def indexedRows (rows : List Row) : List Row := Id.run do
  let mut best : Std.HashMap (List (Int × Nat)) (Int × Nat) := {}
  let mut kept : Array (Option Row) := #[]
  for r in rows do
    if r.ts.isEmpty then continue
    if let some (k, i) := best[r.ts]? then
      if k ≥ r.k then continue
      kept := kept.setIfInBounds i none
    best := best.insert r.ts (r.k, kept.size)
    kept := kept.push (some r)
  return kept.foldl (fun rs r => match r with | some x => x :: rs | none => rs) []

/-- Prepare unmarked inequalities in fact order. Index domains once and
record each finite domain at its first use, in term order. -/
private def eliminationRows (doms : Array Dom) (facts : List Atom) : List Row × List Nat := Id.run do
  let n := facts.length
  let mut seen := Array.replicate doms.size false
  let mut finite := #[]
  let mut rows := #[]
  for f in facts, i in [:n] do
    let mut k := f.k
    let mut ts := []
    for t in f.ts do
      let (a, j) := t
      match doms[j]? with
      | some (.fin [v]) => k := k + a * num v
      | some (.fin _) =>
        ts := t :: ts
        if seen[j]? == some true then continue
        seen := seen.setIfInBounds j true
        finite := finite.push j
      | _ => ts := t :: ts
    if ts.isEmpty && k ≤ 0 then continue
    -- Elimination takes the first positive constant before any pivot.
    -- Its index, like every other weight, refers to the unfiltered facts.
    let row := Row.mk k ts.reverse ⟨fun _ => (List.range n).map fun j => if i == j then 1 else 0⟩
    if ts.isEmpty then return ([row], [])
    rows := rows.push row
  return (rows.toList, finite.toList)

/-- Fourier and Motzkin's elimination. The bounds of a finite cell need no weight, because
`Cube.refutes` takes them into account. -/
partial def eliminate (rows : List Row) : Option (List Nat) :=
  match rows.find? fun r => r.ts.isEmpty && r.k > 0 with
  | some r => some r.weights.get
  | none =>
    -- Keep one row per term list, preserving the first witness on ties.
    -- A new term list can share the whole tail. Only a stronger bound
    -- needs to remove the old row before moving to the front.
    -- A short list costs less to scan than to index. Both paths keep every winning row.
    let rows := if rows.length > 64 then indexedRows rows else
      rows.foldl (init := ([] : List Row)) fun kept r =>
        match r.ts with
        | [] => kept
        | (a, i) :: ts =>
          -- Most rows differ at the first cell. Unpack the incoming term once
          -- for the whole scan and compare the suffix only on a matching head.
          let matchesRow := fun (s : Row) => match s.ts with
            | [] => false
            | (b, j) :: us => Nat.beq j i && (isZero (b - a) && sameTerms us ts)
          match kept.find? matchesRow with
          | none => r :: kept
          | some s => if s.k ≥ r.k then kept else r :: kept.eraseP matchesRow
    -- A linear form has at most one term for each cell. Count both signs in one pass
    -- and visit cells in reverse order of first occurrence. Replacing the best
    -- cell on equal cost then keeps the first cell encountered in the rows.
    let (cells, counts) := Id.run do
      let mut counts : Std.HashMap Nat (Nat × Nat) := {}
      let mut cells := []
      for row in rows do
        for (a, i) in row.ts do
          let old := counts[i]?
          if old.isNone then cells := i :: cells
          let (up, down) := old.getD (0, 0)
          counts := counts.insert i (if a > 0 then up + 1 else up, if a < 0 then down + 1 else down)
      return (cells, counts)
    let cost := fun i =>
      let (up, down) := counts[i]?.getD (0, 0)
      up * down
    match cells.foldl (init := none) fun best i => match best with
      | none => some (i, cost i)
      | some (j, n) => let m := cost i; if m ≤ n then some (i, m) else some (j, n) with
    | none => none
    | some (i, n) =>
      if n > 400 then none else
      let (withI, rest) := rows.partition fun r => r.ts.any (·.2 == i)
      let ups := withI.filter fun r => r.ts.any fun (a, j) => j == i && a > 0
      let downs := withI.filter fun r => r.ts.any fun (a, j) => j == i && a < 0
      eliminate (rest ++ ups.flatMap fun p => downs.filterMap fun q => p.join q i)

/-- Numbers `y ≥ 0` with `rows · y = rhs`, where no `rhs` is negative: the first phase of the simplex method, with
Bland's rule. The columns after the first `n` are the artificial ones. -/
partial def nonneg (n : Nat) (rows : Array (Array Rat)) (rhs : Array Rat) : Option (Array Rat) :=
  let m := rows.size
  -- The last row is what is left of the artificial ones, to be made 0.
  let cost := (List.range n).toArray.map fun j => rows.foldl (fun s r => s + r[j]!) 0
  let rec go (rows : Array (Array Rat)) (rhs : Array Rat) (cost : Array Rat) (total : Rat) (basis : Array Nat) :
      Option (Array Rat) :=
    if total == 0 then
      some ((basis.zip rhs).foldl (fun y (j, b) => if j < n then y.set! j b else y) (Array.replicate n 0))
    else match cost.findIdx? (· > 0) with
    | none => none
    | some j =>
      let best := (List.range m).foldl (init := (none : Option (Rat × Nat × Nat))) fun best (i : Nat) =>
        let a : Rat := (rows[i]!)[j]!
        if a ≤ 0 then best else
        let q : Rat := if rhs[i]! == 0 then 0 else rhs[i]! / a
        match best with
        | some (p, b, _) => if q < p || q == p && basis[i]! < b then some (q, basis[i]!, i) else best
        | none => some (q, basis[i]!, i)
      match best with
      | none => none
      | some (q, _, i) =>
        let a := (rows[i]!)[j]!
        let pivot := (rows[i]!).map fun x => if x == 0 then x else x / a
        let less := fun (f : Rat) (r : Array Rat) => if f == 0 then r else r.mapIdx fun k x =>
          let p := pivot[k]!
          if p == 0 then x else x - f * p
        let rows' := rows.mapIdx fun k r => if k == i then pivot else less r[j]! r
        let cost' := less cost[j]! cost
        let basis' := basis.set! i j
        -- A zero ratio changes the basis and costs, but the pivot's
        -- right-hand side is already zero and every multiple stays zero.
        if q == 0 then go rows' rhs cost' total basis' else
        let rhs' := rhs.mapIdx fun k b => if k == i then q else b - (rows[k]!)[j]! * q
        go rows' rhs' cost' (total - cost[j]! * q) basis'
  go rows rhs cost (rhs.foldl (· + ·) 0) ((List.range m).toArray.map (n + ·))

private theorem floatSet_size (a : FloatArray) (k : USize) (v : Float) (h : k.toNat < a.size) :
    (a.uset k v h).size = a.size := by
  obtain ⟨data⟩ := a
  exact Array.size_uset (xs := data) (i := k) (v := v) h

/-- The columns that such numbers use, found with floating point numbers. Each row ends with its right-hand side. -/
def support (n : Nat) (rows : Array FloatArray) : Option (List Nat) := Id.run do
  let less := fun (f : Float) (p r : FloatArray) => Id.run do
    -- Use native indices only when the full width, including the
    -- right-hand side, fits and both arrays contain that many entries.
    let width := (n + 1).toUSize
    if h : width.toNat = n + 1 ∧ width.toNat ≤ p.size ∧ width.toNat ≤ r.size then
      let rec go (k : USize) (a : FloatArray) (ha : width.toNat ≤ a.size) : FloatArray :=
        if lt : k < width then
          have hk := USize.lt_iff_toNat_lt.mp lt
          have ix := Nat.lt_of_lt_of_le hk ha
          let v := a.uget k ix - f * p.uget k (Nat.lt_of_lt_of_le hk h.2.1)
          go (k + 1) (a.uset k v ix) (by rw [floatSet_size]; exact ha)
        else a
      termination_by width.toNat - k.toNat
      decreasing_by
        have smaller := USize.lt_iff_toNat_lt.mp lt
        have next := Nat.lt_of_le_of_lt (Nat.succ_le_of_lt smaller) width.toNat_lt_size
        rw [USize.toNat_add, USize.toNat_one, Nat.mod_eq_of_lt next]
        omega
      return go 0 r h.2.2
    let mut r := r
    for k in [0:n + 1] do r := r.set! k (r.get! k - f * p.get! k)
    return r
  let mut rows := rows
  let mut basis := (List.range rows.size).toArray.map (n + ·)
  -- With multiplier -1 this is addition. Keep the running sum in
  -- the argument that less updates, leaving the shared input rows alone.
  let mut cost := rows.foldl (fun sum r => less (-1) r sum) (FloatArray.mk (Array.replicate (n + 1) 0))
  for turn in [0:2000] do
    if cost.get! n < 1e-7 then
      return some ((List.range rows.size).filterMap fun i =>
        if basis[i]! < n && (rows[i]!).get! n > 1e-9 then some basis[i]! else none)
    -- The steepest column, and after a while the first, which cannot go round in circles.
    let mut col := n
    let mut top := 1e-9
    for j in [0:n] do
      if cost.get! j > top then
        col := j
        if turn > 300 then break
        top := cost.get! j
    if col == n then return none
    let mut row := rows.size
    let mut low := 0.0
    for i in [0:rows.size] do
      let a := (rows[i]!).get! col
      if a > 1e-9 then
        let q := (rows[i]!).get! n / a
        if row == rows.size || q < low || q == low && basis[i]! < basis[row]! then
          row := i
          low := q
    if row == rows.size then return none
    let pivot := less (1 - 1 / (rows[row]!).get! col) rows[row]! rows[row]!
    for i in [0:rows.size] do
      let r := rows[i]!
      let f := r.get! col
      if i != row && f != 0 then
        rows := rows.set! i default
        rows := rows.set! i (less f pivot r)
    rows := rows.set! row pivot
    cost := less (cost.get! col) pivot cost
    basis := basis.set! row col
  return none

/-- What weights of the facts have to satisfy to show that there is no solution, where cells have marks: rows that
end with their right-hand side, and how many columns there are before that. The marks of one cell count together,
so each value of the cell gives a bound on what the weighted facts say there.
Build rows directly in the representation used by each solve. -/
@[specialize] def system {α} (c : Cube) (facts : Array Atom) (zeros : Nat → α)
    (put : α → Nat → Int → α) : Nat × List α :=
  let n := facts.size
  let cells := (facts.toList.flatMap fun f => f.ts.map (·.2)).eraseDups
  let coef := fun (f : Atom) (i : Nat) => ((f.ts.find? (·.2 == i)).map (·.1)).getD 0
  let free := cells.filter fun i => match nth c.doms i with
    | some .int => true
    | _ => false
  -- For each group of cells that vary together, what the facts have at each value.
  -- A zero value contributes the same row for every cell. Keep it in
  -- its original position, including when it is the only possible value.
  let zero := Array.replicate n (0 : Int)
  let plain := cells.filterMap fun i => match nth c.doms i with
    | some (.fin vs) => some (vs.map fun v =>
      let k := num v
      if k == 0 then zero else facts.map fun f => coef f i * k)
    | _ => none
  let marks := cells.filterMap fun i => match nth c.doms i with
    | some (.mark j vs) => some (i, j, vs)
    | _ => none
  let marked := (marks.map (·.2.1)).eraseDups.filterMap fun j => match nth c.doms j with
    | some (.fin us) =>
      let own := marks.filter (·.2.1 == j)
      -- Membership depends on the cell value alone. One value can
      -- activate several marks, each with its own coefficient per fact.
      some (us.map fun u =>
        let active := own.filterMap fun (i, _, vs) => if F0.V11.mem u vs then some i else none
        facts.map fun f => active.foldl (fun s i => s + coef f i) 0)
    | _ => none
  let groups := (plain ++ marked).map (·.eraseDups)
  let g := groups.length
  let lines := groups.zipIdx.flatMap fun (vs, k) => vs.map fun v => (k, v)
  -- The weights, the bound of each group as a difference, and what each value leaves over.
  let width := n + 2 * g + lines.length
  let zero := zeros (width + 1)
  -- Copy in column order without allocating a pair for every coefficient.
  let weights := fun (v : Array Int) => Id.run do
    let mut r := zero
    for h : i in [:v.size] do r := put r i v[i]
    return r
  let rows := free.map (fun i => weights (facts.map (coef · i))) ++
    lines.zipIdx.map (fun ((k, v), l) =>
      let r := put (weights v) (n + 2 * k) (-1)
      let r := put r (n + 2 * k + 1) 1
      put r (n + 2 * g + l) (-1))
  let one := (List.range g).foldl (fun r k => put (put r (n + 2 * k) 1) (n + 2 * k + 1) (-1))
    (weights (facts.map (·.k)))
  (width, rows ++ [put one width 1])

/-- Weights that show the facts to have no solution, where cells have marks. Floating point numbers say which facts
it takes, and the weights of those are exact. A fact that a cell is above the least integer of the machine, or below
the greatest, is left out, and one that it is beyond them counts as a smaller bound. -/
def contradictionBy (c : Cube) : Option (List Nat) := do
  let facts := (c.facts.zipIdx.filterMap fun (f, i) => if f.k ≤ -2 ^ 32 then none else
    some ({ f with k := min f.k (2 ^ 20) }, i)).toArray
  -- Each entry is written at most once, so zeros already have their
  -- final value. No need to materialize or scan the integer padding.
  let (width, rows) := system c (facts.map (·.1))
    (fun n => FloatArray.mk (Array.replicate n (Float.ofInt 0)))
    (fun r i a => if a == 0 then r else r.set! i (Float.ofInt a))
  let cols ← support width rows.toArray
  let used := (List.range facts.size).filter cols.contains |>.toArray.filterMap fun i => facts[i]?
  let (width, rows) := system c (used.map (·.1))
    (fun n => Array.replicate n (0 : Int)) (fun r i a => r.set! i a)
  let y ← nonneg width (rows.toArray.map fun r => (r.extract 0 width).map fun (a : Int) => (a : Rat))
    (rows.toArray.map fun r => ((r[width]! : Int) : Rat))
  let ws := (y.toList.take used.size).zip (used.toList.map (·.2))
  let scale := ws.foldl (fun (l : Nat) (w, _) => Nat.lcm l w.den) 1
  some ((List.range c.facts.length).map fun i => match ws.find? (·.2 == i) with
    | some (w, _) => (w * (scale : Rat)).num.toNat
    | none => 0)

/-- A row says k + Σ aᵢxᵢ ≤ 0. A component with no positive k admits
the all-zero assignment in the linear relaxation. It cannot contribute
a contradiction. Include finite bounds before grouping, since a domain
can exclude zero. Keep the original rows and their fact indices. -/
private def relevantRows (size : Nat) (rows : List Row) : List Row := Id.run do
  unless rows.any (·.k > 0) do return []
  -- The extra node connects every row that fails at zero.
  let mut groups := UnionFind.emptyWithCapacity (size + 1)
  for _ in [:size + 1] do groups := groups.push.1
  for r in rows do
    let (_, i) :: rest := r.ts | continue
    if i ≥ size then return rows
    if r.k > 0 then groups := groups.union! size i
    for (_, j) in rest do
      if j ≥ size then return rows
      groups := groups.union! i j
  let active := groups.root! size
  return rows.filter fun r => match r.ts with
    | [] => r.k > 0
    | (_, i) :: _ => groups.root! i == active

/-- Weights that show the facts to have no solution. -/
def contradiction (c : Cube) : Option (List Nat) :=
  if c.facts.isEmpty then none else
  -- weigh stops at the end of the weights. Keep every position through the last
  -- used fact and check the shorter witness before handing it to the writer.
  let checked := fun (found : Option (List Nat)) =>
    (found.map fun ws => (ws.reverse.dropWhile (· == 0)).reverse).filter c.refutes
  if c.doms.any (fun | .mark .. => true | _ => false) then checked (contradictionBy c) else
  let doms := c.doms.toArray
  let (rows, cells) := eliminationRows doms c.facts
  let zero : Thunk (List Nat) := ⟨fun _ => List.replicate c.facts.length 0⟩
  let finite := cells.flatMap fun (i : Nat) => match doms[i]? with
    | some (.fin vs) => [(overDomain 1 vs).map fun h => Row.mk (-h) [(1, i)] zero,
        (overDomain (-1) vs).map fun h => Row.mk (-h) [(-1, i)] zero].filterMap id
    | _ => []
  checked (eliminate (relevantRows c.doms.length (rows ++ finite)))

/-! ## Case analysis -/

def moveOf : Want → Option Move
  | .split i => some (.split i)
  | .ask a => some (.ask a)
  | .mark i _ => some (.split i)
  | .quot .. | .stuck => none

def sameWant : Want → Want → Bool
  | .split i, .split j => i == j
  | .mark i _, .mark j _ => i == j
  | .ask a, .ask b => a.k == b.k && sameTerms a.ts b.ts
  | _, _ => false

deriving instance BEq, Hashable for V
deriving instance BEq, Hashable for Dom
deriving instance BEq, Hashable for Atom
deriving instance BEq, Hashable for Cube

/-- How to test a source hypothesis for refutation. Keep a slot even for a
hypothesis that always holds, since vacuity moves use its original index. -/
inductive SourceTest where
  | holds
  | guarded (i : Nat) (v : V) (h : Hyp)
  | full (h : Hyp)

/-- Reuse the hash across lookup, insertion and table growth. Equality
still compares the entire cube, including the order of its facts. -/
structure SourceKey where
  code : UInt64
  cube : Cube
  deriving BEq

instance : Hashable SourceKey := ⟨(·.code)⟩

/-- Scoped to a single step search. The last `count` hypotheses are the source invariant.
The same cube can recur in different action arms and in the assertions on that source. -/
structure SourceChecks where
  count : Nat
  tests : List SourceTest
  saved : IO.Ref (Std.HashMap SourceKey (Option Move))

/-- A predicate's decision tree gets a certificate index on its first use.
A failed application can still be useful at a different successor. -/
inductive FrameStatus where
  | unavailable
  | candidate (frame : Frame)
  | used (index : Nat)

structure Job where
  checks : Option SourceChecks := none
  /-- Only failure to derive a source assertion can ask for a different induction proof. -/
  missing : Nat → IO Unit := fun _ => pure ()
  c : Context
  h : Hint
  names : Array String
  labels : Array String
  frames : IO.Ref (Array Frame)
  /-- For each predicate of the hint its frame. `none` means it has not been tried yet. -/
  known : IO.Ref (Array (Option FrameStatus))
  /-- Most cases for a refutation. -/
  limit : Nat
  /-- Most cases of a guard that are taken one by one. -/
  guards : Nat
  /-- A domain with more elements than this gets a new cell. -/
  fresh : Nat
  /-- So does every domain of integers, but for the ranges in `named`. -/
  drawn : Bool := false
  /-- Abandon a speculative numeric choice as soon as it needs cases. -/
  trial : Bool := false
  /-- The ranges of keys and of other parts whose values are fixed one by one. An integer from such a range is a name. -/
  named : List (Int × Int) := []
  log : Bool
  /-- A landing with more weight than this is split into cases first. -/
  piece : Nat
  /-- The step properties, if they are judged. -/
  judged : Option Judged
  /-- The most values of an integer cell that are taken one by one. -/
  pin : Nat
  /-- Which certificate is being made: `start`, `step`, `own`, `table`, `edges`, `image`, `seen`, `opened` or
  `moved`. -/
  phase : String
  /-- The choices that lead to this branch of the action, the last first. -/
  trail : List String := []
  /-- The first branch that could not be closed. -/
  failed : IO.Ref (Option (Json × Ctx))
  /-- The most cases, with what the hypotheses teach, for one clause of an invariant at the state of the hint. With 0
  a clause goes part by part, as anywhere else. -/
  own : Nat
  /-- Follow a domain by kinds of element, where `cover` finds them. -/
  sets : Bool
  /-- A form of the source whose quotient has no cell yet, with the divisor. -/
  divided : IO.Ref (Option (Int × Atom))
  /-- The request that is judged, with the pattern of its images. -/
  request : Option (Refined × Image) := none

/-- Is this about the states that `init` gives? There a picked value is one new cell, however few there are to pick from,
unless the proof then has to split that cell. -/
def Job.opening (j : Job) : Bool := j.phase == "start" || j.phase == "table"

/-- At the source, individual clauses can use comparisons forced by the hypotheses. -/
def Job.learns (j : Job) : Bool := j.own > 0 && j.phase == "own"

instance : Inhabited Own := ⟨.range (.leaf ())⟩
instance {α} : Inhabited (Case α) := ⟨.move (.split 0) []⟩
instance {δ} : Inhabited (Cert δ) := ⟨.off⟩
instance : Inhabited Total := ⟨.leaf⟩
instance : Inhabited How := ⟨.same⟩
instance : Inhabited Two := ⟨.plain⟩
instance {α} : Inhabited (Sx α) := ⟨.fault⟩

def Job.T (j : Job) : Tables := tables j.c.base.prog j.h

abbrev Make := ReaderT Job IO

def job : Make Job := MonadReader.read

/-- The move that decides this. A quotient without a cell ends the search: the source state gets the cell, and
everything about it is looked for again. -/
def moveFor (w : Want) : Make (Option Move) := do
  let j ← job
  if j.trial then throw (.userError "a symbolic choice needs cases")
  if let .quot d a := w then
    if ["step", "own", "edges", "seen", "moved"].contains j.phase && a.ts.all (·.2 < j.h.cube.doms.length) &&
        !j.h.quots.any (fun (e, b) => d == e && a.k == b.k && sameTerms a.ts b.ts) then
      j.divided.set (some (d, a))
      throw (.userError "a quotient without a cell")
  return moveOf w

def showV : V → String := fun v => (enc v).compress

/-- What is known of the cells, for messages. -/
def describe (x : Ctx) : Make String := do
  let j ← job
  let cells := x.cube.doms.zipIdx.filterMap fun (d, i) =>
    let name := j.names[i]?.getD s!"new{i}"
    match d with
    | .fin [v] => some s!"{name}={showV v}"
    | .fin vs => match nth j.h.cube.doms i with
      | some (.fin ws) => if vs.length == ws.length then none else some s!"{name}:{vs.length}"
      | _ => none
    | _ => none
  let facts := x.cube.facts.map fun f =>
    let sum := f.ts.map fun (a, i) => s!"{a}*{j.names[i]?.getD s!"new{i}"}"
    s!"{f.k} + {String.intercalate " + " sum} <= 0"
  pure (String.intercalate ", " cells ++ " | " ++ String.intercalate "; " facts)

/-- Give up at this branch and record it. The search goes depth first, so it is the first one. `place` is
the predicate of the hint that is lost. -/
def stop {α} (what : String) (x : Ctx) (place : Option Nat := none) : Make α := do
  let j ← job
  if (← j.failed.get).isNone then
    j.failed.set (some (Json.mkObj [("phase", j.phase), ("obligation", what),
      ("predicate", (place.map fun p => (p : Json)).getD .null),
      ("branch", .arr (j.trail.reverse.map Json.str).toArray), ("known", ← describe x)], x))
  throw (.userError s!"{what}\n  at {← describe x}")

def verdict (T : Tables) (c : Cube) (h : Hyp) : Sx Bool :=
  (sev (T h.table) c h.fuel h.env h.body).bind (Sv.truth c)

/-- Enter a source predicate once instead of redoing its call and bindings
on every new cube. Literals and variables give the same symbolic argument
under every split, even when that argument contains cells. Stop before any
expression that might inspect those cells. Each part consumes one fuel. -/
private partial def enterSource (T : Tables) (c : Cube) (h : Hyp) : Hyp :=
  let fixed := fun (e : Core) => e matches .lit _ | .var _
  let enter := match h.body with
    | .call _ args => args.all fixed
    | .let_ a _ => fixed a
    | _ => false
  if enter then
    match h.part T c 0 with
    | some inner => enterSource T c inner
    | none => h
  else h

/-- Classify each source hypothesis once, before exploring the step.
If one answer to its first binary question makes it hold unconditionally,
there is no need to try it while that answer is still possible. For example,
a condition on a member holds when the member is absent. Keep the full test
if a mark or a fact could tie the cell to another choice. -/
def sourceTest (T : Tables) (c : Cube) (h : Hyp) : SourceTest := Id.run do
  let h := enterSource T c h
  match verdict T c h with
  | .ok b => return if b == h.value then .holds else .full h
  | .need (.split i) =>
    let some (.fin [a, b]) := nth c.doms i | return .full h
    if c.doms.any (fun | .mark j _ => j == i | _ => false) then return .full h
    let holds := fun v => match verdict T (c.fix i v) h with
      | .ok r => r == h.value
      | _ => false
    let some v := [a, b].find? holds | return .full h
    return .guarded i v h
  | _ => return .full h

def SourceTest.refuted (T : Tables) (c : Cube) : SourceTest → Bool
  | .holds => false
  | .full h => h.refuted T c
  | .guarded i v h =>
    match nth c.doms i with
    | some (.fin vs) => (!mem v vs || c.facts.any (·.ts.any (·.2 == i))) && h.refuted T c
    | _ => h.refuted T c

/-- Has this context no assignment, by one hypothesis or by the facts? -/
def disproved {α} (c : Cube) (hs : List α) (refuted : α → Bool) : Option Move :=
  match hs.findIdx? refuted with
  | some i => some (.vacuous i)
  | none => (contradiction c).map .absurd

/-- A guard or a local assumption prepends hypotheses. Check those every time, then
reuse the source check only on an equal cube, including its ordered facts. A vacuous
move names a hypothesis by its position in the full context. -/
def dead (x : Ctx) : Make (Option Move) := do
  let j ← job
  let some checks := j.checks | return disproved x.cube x.hyps (Hyp.refuted j.T x.cube)
  let n := x.hyps.length - checks.count
  if let some i := (x.hyps.take n).findIdx? (Hyp.refuted j.T x.cube) then return some (.vacuous i)
  let key : SourceKey := ⟨hash x.cube, x.cube⟩
  let d ← match (← checks.saved.get)[key]? with
    | some d => pure d
    | none => do
      let d := disproved x.cube checks.tests (SourceTest.refuted j.T x.cube)
      -- Bound storage by the existing case budget. Eviction only repeats work.
      checks.saved.modify fun old => if old.size ≥ j.limit then {} else old.insert key d
      pure d
  match d with
  | some (.vacuous i) => return some (.vacuous (i + n))
  | _ => return d

def _root_.F0.V11.Sym.Move.cases (T : Tables) (x : Ctx) (m : Move) : List Ctx := (m.open T x).getD []

/-- Cases that all contradict a hypothesis or the facts. It takes the question that leaves the fewest
cases open. A case in which every hypothesis holds is a real one, so the search ends there. -/
partial def refute (left : IO.Ref Nat) (x : Ctx) : Make (Option (Case Empty)) := do
  if let some m ← dead x then return some (.move m [])
  if (← left.get) == 0 then return none
  left.modify (· - 1)
  let T := (← job).T
  let wants := x.hyps.foldl (init := ([] : List Want)) fun ws h => match verdict T x.cube h with
    | .need .stuck => ws
    | .need w => if ws.any (sameWant w) then ws else w :: ws
    | _ => ws
  let mut best : Option (Nat × Nat × Move × List (Ctx × Option Move)) := none
  for w in wants.reverse do
    let some m := moveOf w | continue
    let ys := m.cases T x
    let width := ys.length
    let mut kids := []
    let mut alive := 0
    for y in ys do
      let d ← dead y
      if d.isNone then
        alive := alive + 1
        -- More children can only increase this count. At a tie only
        -- a wider split can replace the current choice.
        if let some (a, n, _) := best then
          if alive > a || alive == a && width ≤ n then break
      kids := (y, d) :: kids
    -- A losing split stopped before recording its last live child.
    if kids.length == width then best := some (alive, width, m, kids.reverse)
    if alive == 0 then break
  let some (_, _, m, kids) := best | return none
  let mut out := []
  for (y, d) in kids do
    match d with
    | some d => out := .move d [] :: out
    | none =>
      let some t ← refute left y | return none
      out := t :: out
  return some (.move m out.reverse)

def close (x : Ctx) : Make (Option (Case Empty)) := do refute (← IO.mkRef (← job).limit) x

partial def _root_.F0.V11.Sym.Case.map {α β} (f : α → β) : Case α → Case β
  | .leaf a => .leaf (f a)
  | .move m kids => .move m (kids.map (Case.map f))

partial def _root_.F0.V11.Sym.Case.into {α} : Case Empty → Case α
  | .move m kids => .move m (kids.map Case.into)

partial def _root_.F0.V11.Sym.Case.cert {δ} : Case Empty → Cert δ
  | .move m kids => .move m (kids.map Case.cert)

partial def _root_.F0.V11.Sym.Case.total {α} : Case α → Total
  | .leaf _ => .leaf
  | .move m kids => .move m (kids.map Case.total)

/-- Integer cells with bounds, few enough values apart, as questions for an operator without a rule. -/
def pins (x : Ctx) (most : Nat) : List Move :=
  x.cube.doms.zipIdx.filterMap fun (d, i) => match d with
    | .int =>
      let bound := fun (a : Int) => x.cube.facts.filterMap fun f => match f.ts with
        | [(b, j)] => if j == i && a == b then some f.k else none
        | _ => none
      match (bound (-1)).max?, (bound 1).max? with
      | some lo, some k => if lo ≤ -k && -k - lo < most then some (.pin i lo (-k - lo + 1).toNat) else none
      | _, _ => none
    | _ => none

/-- The cell whose value lets the evaluation go on. -/
def pinFor (ev : Cube → Sx Bool) (x : Ctx) : Make (Option Move) := do
  let j ← job
  if j.pin == 0 then return none
  let ms := pins x j.pin
  let helps := fun (m : Move) => match (m.cases j.T x).head? with
    | some y => match ev y.cube with
      | .need .stuck => false
      | _ => true
    | none => false
  return (ms.find? helps).orElse fun _ => ms.head?

/-- Ask a hypothesis a question that it answers itself. Testing all the other hypotheses at every
potential question is expensive. Both branches of the chosen question still go through `dead`. -/
def lesson (x : Ctx) : Make (Option Move) := do
  let T := (← job).T
  for h in x.hyps do
    let .need (.ask a) := verdict T x.cube h | continue
    let m := Move.ask a
    for y in m.cases T x do
      if h.refuted T y.cube && (contradiction y.cube).isNone then return some m
  return none

/-- A solved child needs no refutation. Charge it provisionally and keep its
context only until we know whether the case budget suffices. -/
structure CaseBudget where
  left : IO.Ref Nat
  pending : IO.Ref (List Ctx)
  prune : Bool

/-- Only a child that `dead` would have skipped can pay for another case. -/
def CaseBudget.spend (b : CaseBudget) : Make Bool := do
  if (← b.left.get) > 0 then
    b.left.modify (· - 1)
    return true
  for y in ← b.pending.get do
    b.pending.modify List.tail
    if (← dead y).isSome then return true
  return false

/-- A tree whose leaves pass `ev`. With `learn` it first asks what the hypotheses answer. -/
partial def cases (b : CaseBudget) (ev : Cube → Sx Bool) (x : Ctx) (learn : Bool) (answer : Sx Bool) :
    Make (Option (Case Unit)) := do
  unless ← b.spend do return none
  match answer with
  | .ok true => return some (.leaf ())
  | .need w =>
    -- moveFor can request a quotient even when a lesson takes priority.
    -- Only the fallback needs to enumerate and try bounded integer values.
    let first := (← if learn then lesson x else pure none).or (← moveFor w)
    match ← if first.isSome then pure first else pinFor ev x with
    | none => return (← close x).map Case.into
    | some m =>
      let mut out := []
      for y in m.cases (← job).T x do
        let r := ev y.cube
        if let .ok true := r then
          if !b.prune && (← b.left.get) > 0 then
            b.left.modify (· - 1)
            b.pending.modify (y :: ·)
            out := .leaf () :: out
            continue
        match ← dead y with
        | some d => out := .move d [] :: out
        | none =>
          let some t ← cases b ev y learn r | return none
          out := t :: out
      return some (.move m out.reverse)
  | _ => return (← close x).map Case.into

/-- Callers collecting values from the leaves still need impossible branches pruned. -/
def casesUpTo (n : Nat) (ev : Cube → Sx Bool) (x : Ctx) (learn : Bool := false) (prune : Bool := false) :
    Make (Option (Case Unit)) := do
  if n == 0 then return none
  let b : CaseBudget := ⟨← IO.mkRef n, ← IO.mkRef [], prune⟩
  cases b ev x learn (ev x.cube)

/-- Try the same proof order at a universal and at the call that enters it. -/
private def universalRows (p : Prog) : Core → Bool
  | .all .. => true
  | .call f _ => (nth p.funcs f matches some (.all ..))
  | _ => false

/-- The term is a Boolean, and the wanted one. Small terms are evaluated case by case, larger ones go
part by part. -/
partial def total (tb : Table) (want : Option Bool) (x : Ctx) (n : Nat) (env : List Sv) (e : Core) :
    Make (Option Total) := do
  if let some m ← dead x then return some (.move m [])
  let j ← job
  let p := j.T tb
  let leaf := fun (c : Cube) => (sev p c n env e).bind fun s =>
    if s.wanted c want then .ok true else if want.isNone then undecided c [s] else
      (s.truth c).bind fun _ => .ok false
  let quick := fun (k : Nat) => do pure ((← casesUpTo k leaf x).map Case.total)
  -- A flat trial across independent conjuncts or rows builds their
  -- Cartesian product. Open the call and try the parts first when
  -- reassembling a source assertion. Keep the flat fallback below.
  let learn := j.learns && want.isSome
  let whole := match e with
    | .ite _ _ b => isLit false b && want == some true
    | .call .. | .let_ .. => true
    | _ => false
  let separate := j.phase == "own" && want == some true && (whole || (e matches .all ..))
  -- Split independent rows before trying their Cartesian product, both
  -- for successor invariants and for properties of the transition.
  let stepRows := (j.phase == "step" || (j.phase == "edges" && tb.same .steps)) &&
    want == some true && universalRows p e
  if learn || separate || stepRows || (e matches .let_ ..) then
    if let .ok true := leaf x.cube then return some .leaf
  else if let some t ← quick 24 then return some t
  if learn then
    unless whole do
      if let some t ← casesUpTo j.own leaf x (learn := true) then return some t.total
  let k + 1 := n | return none
  let ev := sev p x.cube k env
  let branch := fun (w : Want) => do
    let some m ← moveFor w | return none
    let mut out := []
    let ys := m.cases j.T x
    -- Try present elements first. Otherwise an early tag can stay absent
    -- while we enumerate every ordering of later symbolic payloads.
    -- The proof must still follow the original order of the move's cases.
    let presentFirst := match e, m with
      | .all .., .split i => match nth x.cube.doms i with
        | some (.fin [.bool false, .bool true]) => true
        | _ => false
      | _, _ => false
    for y in (if presentFirst then ys.reverse else ys) do
      let some t ← total tb want y n env e | return none
      out := t :: out
    return some (.move m (if presentFirst then out else out.reverse))
  let under := fun (c : Core) (b : Bool) => x.assume ⟨tb, k, env, c, b⟩
  let parts ← match e with
    | .op .not [a] => pure ((← total tb (want.map (!·)) x k env a).map .flip)
    | .ite c a b => do
      let keep := if isLit false b && want == some true then some true
        else if isLit true a && want == some false then some false else none
      match keep with
      | some r => match ← total tb (some r) x k env c with
        | some i => pure ((← total tb want (under c r) k env (if r then a else b)).map (.know r i))
        | none => pure none
      | none => match ← total tb none x k env c with
        | some i => match ← total tb want (under c true) k env a with
          | some y => pure ((← total tb want (under c false) k env b).map (.cond i y))
          | none => pure none
        | none => pure none
    | .all d b | .exists_ d b => do
      let last := match e with | .all .. => true | _ => false
      if !allows want last then pure none else
      match sElements x.cube (ev d) with
      | .ok ss => do
        let mut out := []
        for s in ss do
          let some t ← total tb want x k (s :: env) b | return none
          out := t :: out
        pure (some (.each out.reverse))
      | .need w => branch w
      | .fault => pure none
    | .let_ a b => match ev a with
      | .ok s => do pure ((← total tb want x k (s :: env) b).map .let_)
      | .need w => branch w
      | .fault => pure none
    | .call f args => match sEvals ev args, nth p.funcs f with
      | .ok ss, some b => do pure ((← total tb want x k (sFrame ss []) b).map .call)
      | .need w, _ => branch w
      | _, _ => pure none
    | .match_ s arms => match ev s with
      | .ok s => match sSelect x.cube (sev p x.cube k) s env arms with
        | .ok (some (env', b)) => do pure ((← total tb want x k env' b).map .match_)
        | .need w => branch w
        | _ => pure none
      | .need w => branch w
      | .fault => pure none
    | _ => pure none
  match parts with
  | some t => return some t
  | none => quick (← job).limit

/-! ## Predicates of a state -/

/-- The cell, and the one that it asks about if it is a mark. -/
def withSource (c : Cube) (i : Nat) : List Nat :=
  match nth c.doms i with
  | some (.mark j _) => [i, j]
  | _ => [i]

/-- A predicate decided once and for all, with every cell it does not read left open. -/
partial def frameOf (tb : Table) (f : Nat) : Make (Option Frame) := do
  let j ← job
  let T := j.T
  let ev := fun (pat : Sv) (c : Cube) => sev (T tb) c budget [pat] (.call f [.var 0])
  let rec go (left : IO.Ref Nat) (reads : IO.Ref (List Nat)) (x : Ctx) : Make (Option (Case Unit)) := do
    if (← left.get) == 0 then return none
    left.modify (· - 1)
    let r := ev j.h.shape x.cube
    if F0.V11.Sym.known x.cube r then return some (.leaf ())
    let w := match r with
      | .ok s => undecided (α := Unit) x.cube [s]
      | .need w => .need w
      | .fault => .fault
    match w with
    | .need w => match moveOf w with
      | none => return none
      | some m =>
        reads.modify ((match m with
          | .split i => withSource x.cube i
          | .ask a => a.ts.flatMap fun t => withSource x.cube t.2
          | _ => []) ++ ·)
        let mut out := []
        for y in m.cases T x do
          let t ← if let some d := (contradiction y.cube).map Move.absurd then pure (.move d []) else
            let some t ← go left reads y | return none
            pure t
          out := t :: out
        return some (.move m out.reverse)
    | _ => return none
  let reads ← IO.mkRef []
  let some _ ← go (← IO.mkRef 3000) reads ⟨⟨j.h.cube.doms, []⟩, []⟩ | return none
  -- Again with the facts that are only about cells that it reads, which can rule out cases.
  let read ← reads.get
  let doms := j.h.cube.doms.zipIdx.map fun (d, i) => if read.contains i then d else .any
  let facts := j.h.cube.facts.filter fun a => a.ts.all fun t => read.contains t.2
  let some tree ← go (← IO.mkRef 3000) reads ⟨⟨doms, facts⟩, []⟩ | return none
  let r : Frame := ⟨tb, f, doms, j.h.shape, tree, facts, false⟩
  let r := { r with whole := r.within j.h }
  return if r.decides T then some r else none

def frameAt (tb : Table) (f place : Nat) (fits : Frame → Bool) : Make (Option Nat) := do
  let j ← job
  let save := fun status => j.known.modify (·.set! place (some status))
  let status ← match (← j.known.get)[place]?.join with
    | some r => pure r
    | none => do
      let r := ((← frameOf tb f).map FrameStatus.candidate).getD .unavailable
      save r
      pure r
  match status with
  | .unavailable => return none
  | .used i => return if (← j.frames.get)[i]?.any fits then some i else none
  | .candidate r =>
    unless fits r do return none
    let i := (← j.frames.get).size
    j.frames.modify (·.push r)
    save (.used i)
    return some i

/-- Why predicate `f` holds of `s`. `cells` are the cells of `s` in the skeleton, where they are
known, and `place` is the predicate's place in the hint. -/
def whyTrue (x : Ctx) (tb : Table) (f : Nat) (s : Sv) (cells : Option (List Sv)) (place : Option Nat)
    : Make (Option Why) := do
  let j ← job
  let T := j.T
  if let some i := x.hyps.findIdx? fun h => h.says T x.cube tb f true s then return some (.hyp i)
  let call := Core.call f [.var 0]
  let ev := fun (c : Cube) => (sev (T tb) c budget [s] call).bind (Sv.truth c)
  if let .ok true := ev x.cube then return some (.case (.leaf ()))
  if let (some cells, some place) := (cells, place) then
    let olds := (List.range j.h.cube.doms.length).map Sv.cell
    let was := testHyp tb f true j.h.shape
    if let some i := x.hyps.findIdx? fun h => h.says T x.cube tb f true j.h.shape && h.fuel == was.fuel then
      -- Check the candidate in a singleton table before assigning its real index.
      let fits := fun r => (Why.same i 0 (olds.zip cells)).check T [r] x tb f true s
      if let some r ← frameAt tb f place fits then return some (.same i r [])
      if j.log then (← IO.getStderr).putStrLn "  no applicable frame"
  -- A predicate starting with a binding can share it across the parts of
  -- the proof. Enter the unary call with the same argument and fuel as Total.check.
  if let some body@(.let_ ..) := nth (T tb).funcs f then
    if let some t ← total tb (some true) x (budget - 1) [s] body then return some (.parts (.call t))
  -- The outer flat trial would still multiply all rows before total ran.
  let parts := fun _ : Unit => total tb (some true) x budget [s] call
  if j.phase == "own" || (j.phase == "step" && universalRows (T tb) call) then
    if let some t ← parts () then return some (.parts t)
    return (← casesUpTo 200 ev x).map .case
  if let some t ← casesUpTo 200 ev x then return some (.case t)
  if j.log then (← IO.getStderr).putStrLn "  not in 200 cases"
  return (← parts ()).map .parts

/-! ## Weight

About how much work the kernel has with a certificate. The numbers are rough. -/

partial def Case.weight {α} (leaf : α → Nat) : Case α → Nat
  | .leaf a => leaf a
  | .move _ kids => 3 + (kids.map (Case.weight leaf)).sum

partial def Total.weight : Total → Nat
  | .leaf => 3
  | .move _ kids | .each kids => 3 + (kids.map Total.weight).sum
  | .flip a | .let_ a | .call a | .match_ a => 1 + Total.weight a
  | .cond a b c => 1 + Total.weight a + Total.weight b + Total.weight c
  | .know _ a b => 1 + Total.weight a + Total.weight b

def Why.weight : Why → Nat
  | .case t => Case.weight (fun _ => 3) t
  | .parts t => Total.weight t
  | .hyp _ => 2
  | .same .. => 10

def Land.weight : Land → Nat
  | .cross ls ts _ ps => 10 + ((ls ++ ps).map Why.weight).sum + (ts.map Total.weight).sum
  | .bar ls b l r is => 10 + ((ls ++ is).map Why.weight).sum + ((l :: b).map Total.weight).sum +
      Case.weight (fun _ => 3) r
  | .keep ls _ ps => 10 + (ls.map Why.weight).sum + (ps.map Why.weight).sum
  | .rest ls _ _ ps => 30 + (ls.map Why.weight).sum + (ps.map fun | .same .. => 2 | w => Why.weight w).sum
  | .drop b l r is => 10 + ((l :: b ++ is).map Why.weight).sum + Case.weight (fun _ => 3) r

/-- The questions that a certificate asks, those on the way to more cases more often. -/
partial def Case.asks {α} (leaf : α → List Move) : Case α → List Move
  | .leaf a => leaf a
  | .move m kids => (if kids.length > 1 then [m] else []) ++ kids.flatMap (Case.asks leaf)

partial def Total.asks : Total → List Move
  | .leaf => []
  | .move m kids => (if kids.length > 1 then [m] else []) ++ kids.flatMap Total.asks
  | .each kids => kids.flatMap Total.asks
  | .flip a | .let_ a | .call a | .match_ a => Total.asks a
  | .cond a b c => Total.asks a ++ Total.asks b ++ Total.asks c
  | .know _ a b => Total.asks a ++ Total.asks b

def Why.asks : Why → List Move
  | .case t => Case.asks (fun _ => []) t
  | .parts t => Total.asks t
  | _ => []

def Land.asks : Land → List Move
  | .cross ls ts _ ps => (ls ++ ps).flatMap Why.asks ++ ts.flatMap Total.asks
  | .bar ls b l r is => (ls ++ is).flatMap Why.asks ++ (l :: b).flatMap Total.asks ++ Case.asks (fun _ => []) r
  | .keep ls _ ps | .rest ls _ _ ps => (ls ++ ps).flatMap Why.asks
  | .drop b l r is => (l :: b ++ is).flatMap Why.asks ++ Case.asks (fun _ => []) r

/-- How a proof takes numbers apart: the questions about sums, the splits of a number of the state into its values, and the
splits of cells that the state does not have. For a reader, and nothing depends on it. -/
def tally (c : Cube) (ms : List Move) : String :=
  let count := fun (p : Move → Bool) => (ms.filter p).length
  let asks := count fun | .ask _ => true | _ => false
  let values := count fun
    | .split i => match nth c.doms i with
      | some (.fin vs) => vs.all isInt
      | _ => false
    | .pin .. => true
    | _ => false
  let new := count fun | .split i => i ≥ c.doms.length | _ => false
  s!"{asks}\t{values}\t{new}"

/-- The question asked most often, breaking ties in order of first use. -/
def often (ms : List Move) (least : Nat := 1) : Option Move :=
  let keys := ms.filterMap fun m => match m with
    | .split _ | .ask _ => some ((enc m).compress, m)
    | _ => none
  let counts := keys.foldl (init := ({} : Std.HashMap String Nat)) fun acc (k, _) =>
    acc.insert k (acc.getD k 0 + 1)
  let most := keys.foldl (init := (none : Option (Nat × Move))) fun best (k, m) =>
    let n := counts.getD k 0
    match best with
    | some (o, _) => if n > o then some (n, m) else best
    | none => some (n, m)
  most.bind fun (n, m) => if n ≥ least then some m else none

/-! ## Landing -/

/-- Optional map rows and constructor alternatives both have fixed keys. -/
def keyedEntries : List Sv → Bool
  | .con 0 [.val _, _] :: _ => true
  | _ => false

structure TaggedLayout where
  width : Nat
  onKey : Bool

/-- Consecutive alternatives 0, 1, ... at each position, on the element
itself for sequences or on the first field of a map entry. -/
def taggedLayout : List Sv → Option TaggedLayout
  | .con 0 _ :: .con 1 _ :: rest => some ⟨2 + rest.findIdx (· matches .con 0 _), false⟩
  | .con 0 [.con 0 _, _] :: .con 0 [.con 1 _, _] :: rest =>
    some ⟨2 + rest.findIdx (· matches .con 0 [.con 0 _, _]), true⟩
  | _ => none

/-- The first thing that keeps a term from fitting the pattern, or the terms for its cells. -/
partial def fitting (c : Cube) (pat s : Sv) (σ : Array (Option Sv)) : Sx (Array (Option Sv)) :=
  let all := fun (ps ss : List Sv) => if ps.length != ss.length then .fault else
    (ps.zip ss).foldl (init := .ok σ) fun r (p, s) => r.bind fun σ => fitting c p s σ
  match pat with
  | .cell i => .ok (σ.set! i (some s))
  | .val v => (c.same sameDepth (.val v) s).bind fun b => if b then .ok σ else .fault
  | .con t ps => match s.fields c with
    | some (u, ss) => if t == u then all ps ss else .fault
    | none => undecided c [s]
  | .list ps => match s.elems c with
    | some ss => all ps ss
    | none => undecided c [s]
  | .lin .. => .need .stuck
  | .pick gs xs =>
    let put := fun (σ : Array (Option Sv)) (g : Bit) (s : Sv) => match g with
      | .cell i => σ.set! i (some s)
      | .lit _ | .any _ => σ
    let fixedKeys := xs.all (· matches .val _)
    if sameSlots c (c.same sameDepth) pat s then
      -- Keep the selectors and the payload cells together. Reading the
      -- concrete list here would split every unchanged collection on length.
      let σ := gs.foldl (fun σ g => put σ g g.sv) σ
      xs.foldl (init := .ok σ) fun r x => r.bind fun σ => fitting c x x σ
    else if let some (hs, ws) := (if fixedKeys then s.setOf c else none) then
      -- A key outside a proposed universe must be absent, even if all
      -- the keys that do have bits could be fitted successfully.
      let keys := xs.filterMap fun | .val u => some u | _ => none
      match (hs.zip ws).find? (fun (h, w) => match h with
        | .any _ => true
        | .lit false => false
        | _ => !F0.V11.mem w keys) with
      | some (.lit true, _) => .fault
      | some (h, _) => Bit.ask c h
      | none => .ok ((gs.zip keys).foldl (init := σ) fun σ (g, u) => put σ g (bitOf u hs ws).sv)
    else if let some ⟨width, onKey⟩ := taggedLayout xs then match s.elems c with
      | none => undecided c [s]
      | some ss =>
        let slots := (gs.zip xs).toArray
        if ss.length * width > slots.size then .fault else
        let σ := gs.foldl (fun σ g => put σ g (bool false)) σ
        ss.zipIdx.foldl (init := .ok σ) fun r (y, i) => r.bind fun σ =>
          let target := if !onKey then y else
            match y.fields c with
            | some (0, [key, _]) => key
            | _ => y
          match target.fields c with
          | none => undecided c [target]
          | some (tag, _) =>
            if tag ≥ width then .fault else
            match slots[i * width + tag]? with
            | some (g, x) => fitting c x y (put σ g (bool true))
            | none => .fault
    -- A returned set can have a known order but symbolic fields. Match
    -- those entries against the fixed keys in order, asking for bounds
    -- through the same equality check as any other literal pattern.
    else if fixedKeys || keyedEntries xs then match s.elems c with
      | none =>
        -- A write can preserve all row positions while forcing one bit.
        -- Keep the ordinary landing checks on both selectors and payloads.
        match s with
        | .pick hs ys =>
          if keyedEntries xs && gs.length == hs.length && gs.length == xs.length &&
              xs.length == ys.length && hs.all (·.boolean c) &&
              (gs.zip hs).all (fun (g, h) => (g matches .cell _) ||
                ((g matches .lit true) && (h matches .lit true))) &&
              (xs.zip ys).all (fun
                | (.con 0 [.val k, _], .con 0 [.val u, _]) => k.same u
                | _ => false) then
            let σ := (gs.zip hs).foldl (fun σ (g, h) => put σ g h.sv) σ
            (xs.zip ys).foldl (init := .ok σ) fun r (x, y) => r.bind fun σ => fitting c x y σ
          else undecided c [s]
        | _ => undecided c [s]
      | some ss =>
        -- Only a matching row consumes an entry. Every entry must fit, and the
        -- cube checks the constructor counts where the pattern requires them.
        let init : Sx (Array (Option Sv) × List Sv) := .ok (σ, ss)
        let r := (gs.zip xs).foldl (init := init) fun r (g, x) => r.bind fun (σ, rest) =>
          let skip := if g matches .lit true then Sx.fault else Sx.ok (put σ g (bool false), rest)
          match rest with
          | [] => skip
          | y :: ys => match fitting c x y σ with
            | .ok τ => .ok (put τ g (bool true), ys)
            | .fault => skip
            | .need w => .need w
        r.bind fun (τ, rest) => if rest.isEmpty then .ok τ else .fault
    else match s.elems c with
      | some ss => if ss.length > xs.length then .fault else
        let σ := gs.zipIdx.foldl (init := σ) fun σ (g, i) => put σ g (bool (decide (i < ss.length)))
        (xs.zip ss).foldl (init := .ok σ) fun r (x, s) => r.bind fun σ => fitting c x s σ
      | none => undecided c [s]

/-- A term for each cell of the skeleton. An element that is not there may be any, and a mark says what the term
for its cell says. `none` if there is no term for that. -/
def seating (c : Cube) (doms : List Dom) (σ : Array (Option Sv)) : List (Option Sv) :=
  let own := (σ.toList.zip doms).map fun (s, d) => s.getD (match d with
    | .fin (v :: _) => .val v
    | .int => .val (.int 0)
    | _ => .val (.bool false))
  (own.zip doms).map fun (s, d) => match d with
    | .mark i vs => (own[i]?).bind (c.marks · vs)
    | _ => some s

/-- What to do with a state in this context. `from_` is its source, if step constraints judge the two. -/
partial def landing (from_ : Option Sv) (x : Ctx) (s : Sv) : Make Landing := do
  let j ← job
  let T := j.T
  let branch : Want → String → Make Landing := fun w what => do
    let some m ← moveFor w | stop s!"stuck: {what}" x
    let kids ← (m.cases T x).mapM fun y => do
      match ← dead y with
      | some d => pure (.move d [])
      | none => landing from_ y s
    pure (.move m kids)
  -- Reasons that are too much for one theorem are looked for again in each case of a question.
  let light : List Why → Land → Make Landing := fun ws l => do
    if (ws.map Why.weight).sum ≤ j.piece then return .leaf l
    let questions := ws.map Why.asks
    let some frequent := often questions.flatten | return .leaf l
    -- Keep linear comparisons, which can rule out a case outright. Among finite
    -- splits, a late test may occur many times in just one branch. Prefer a cell
    -- that every branching proof asks about first.
    let m := match frequent, questions.filterMap List.head? with
      | .split _, .split i :: rest =>
        if rest.all (fun | .split k => k == i | _ => false) then Move.split i else frequent
      | _, _ => frequent
    let ys := m.cases T x
    if ys.length < 2 then return .leaf l
    .move m <$> ys.mapM fun y => do
      match ← dead y with
      | some d => pure (.move d [])
      | none => landing from_ y s
  let closed : String → Make Landing := fun what => do
    match ← close x with
    | some t => pure (Case.into t)
    | none => stop what x
  -- An excluded state still has to be one that breaks no invariant of the model.
  let outside : (Case Unit → List Why → Land) → Make Landing := fun land => do
    let p := j.c.base
    let some range ← (if p.bounded then
        casesUpTo j.limit (fun c => sWithin p.prog.defs c typeDepth p.state s) x else pure (some (.leaf ())))
      | stop "range outside the constraints" x
    let invs ← p.invariants.mapM fun f => do
      let some w ← whyTrue x .model f s none none | stop s!"invariant {f} outside the constraints" x
      pure w
    light invs (land range invs)
  -- The constraints decide whether the state is kept.
  let limits := j.c.filters.map (·.pred)
  let mut held := 0
  for f in limits do
    match (sev (T .model) x.cube budget [s] (.call f [.var 0])).bind (Sv.truth x.cube) with
    | .need w => return ← branch w "constraint"
    | .fault => return ← closed "a constraint faults"
    | .ok true => held := held + 1
    | .ok false =>
      let ok := Why.case (.leaf ())
      return ← outside (.drop (List.replicate held ok) ok)
  let whys := List.replicate held (Why.case (.leaf ()))
  -- Then the step constraints, on the source and the state, up to the first that is false.
  let mut crossed := 0
  if let some a := from_ then
    for k in j.c.steps do
      match (sev (T .model) x.cube budget [a, s] (.call k.pred [.var 0, .var 1])).bind (Sv.truth x.cube) with
      | .need w => return ← branch w "step constraint"
      | .fault => return ← closed "a step constraint faults"
      | .ok true => crossed := crossed + 1
      | .ok false => return ← outside (.bar whys (List.replicate crossed .leaf) .leaf)
  match fitting x.cube j.h.shape s (Array.replicate j.h.cube.doms.length none) with
  | .need w => branch w "shape"
  | .fault => closed "the state does not fit the skeleton"
  | .ok σ =>
    let seats := seating x.cube j.h.cube.doms σ
    let cells := seats.map (·.getD (.val (.bool false)))
    for (d, s) in j.h.cube.doms.zip seats do
      if let (.mark i _, none) := (d, s) then
        match frees x.cube [cells[i]?.getD (.val (.bool false))] with
        | some i => return ← branch (.split i) "mark"
        | none => stop "a mark has no term" x
    for (d, s) in j.h.cube.doms.zip cells do
      unless x.cube.inDom cells d s do
        match frees x.cube [s] with
        | some i => return ← branch (.split i) "domain"
        | none =>
          let .fin vs := d | return ← closed "a cell leaves its domain"
          let sides := match x.cube.slotBounds s vs with
            | some (low, high) => [high, low]
            | none => match s.form x.cube with
              | some a =>
                [(overDomain 1 vs).map (fun n => a.sub (.const n)),
                 (overDomain (-1) vs).map (fun n => (a.scale (-1)).sub (.const n))].filterMap id
              | none => []
          for side in sides do
            unless x.cube.entails side do
              if x.cube.entails side.neg then return ← closed "a cell leaves its domain"
              return ← branch (.ask side) "domain"
          return ← closed "a cell leaves its domain"
    for a in j.h.cube.facts do
      match x.cube.formOf cells a.k a.ts with
      | none => stop "a fact does not apply" x
      | some y => unless x.cube.entails y do
          if x.cube.entails y.neg then return ← closed "a fact is lost"
          return ← branch (.ask y) "fact"
    let preds ← j.h.preds.zipIdx.mapM fun ((tb, f), place) => do
      if j.log then (← IO.getStderr).putStrLn s!"predicate {place} at {← describe x}"
      let some w ← whyTrue x tb f s (some cells) (some place)
        | stop s!"predicate {place} is lost: {j.labels[place]?.getD ""}" x (some place)
      pure w
    if from_.isSome then return ← light preds (.cross whys (List.replicate crossed .leaf) cells preds)
    -- Several predicates that only read what the step left alone share one look at the two states.
    let still := cells.zipIdx.map fun (t, i) => x.cube.equal (.cell i) t
    let shared := Land.rest whys cells still preds
    if (preds.filter fun | .same .. => true | _ => false).length > 1 && land j.c j.h (← j.frames.get).toList x s shared then
      light preds shared
    else light preds (.keep whys cells preds)

/-! ## Actions -/

/-- Assume every part of a conjunction, so that each can contradict a case by itself. -/
partial def explode (T : Tables) (x : Ctx) (i : Nat) : List Move × Ctx :=
  match nth x.hyps i with
  | none => ([], x)
  | some h =>
    let parts := match h.value, h.body with
      | true, .ite _ _ (.lit (.bool false)) | false, .ite _ (.lit (.bool true)) _ => 2
      | _, .call .. | _, .let_ .. | _, .op .not _ => 1
      | true, .all d _ | false, .exists_ d _ => match h.fuel with
        | n + 1 => match sElements x.cube (sev (T h.table) x.cube n h.env d) with
          | .ok ss => ss.length
          | _ => 0
        | 0 => 0
      | _, _ => 0
    (List.range parts).foldl (init := ([], x)) fun (ms, y) p =>
      let m := Move.part (i + (y.hyps.length - x.hyps.length)) p
      match m.open T y with
      | some [z] => let (more, w) := explode T z 0; (ms ++ m :: more, w)
      | _ => (ms, y)

/-- How many cases a guard has, if they are few. -/
partial def count (left : IO.Ref Nat) (ev : Cube → Sx Bool) (x : Ctx) : Make Bool := do
  if (← left.get) == 0 then return false
  left.modify (· - 1)
  match ev x.cube with
  | .need w => match moveOf w with
    | none => return false
    | some m =>
      for y in m.cases (← job).T x do
        if (← dead y).isNone then unless ← count left ev y do return false
      return true
  | _ => return true

/-- Integers that count or measure something: they are not all of the range of a key. -/
def amounts (named : List (Int × Int)) (vs : List V) : Bool :=
  let zs := vs.filterMap fun | .int z => some z | _ => none
  match zs.min?, zs.max? with
  | some a, some b => zs.length == vs.length && !(named.contains (a, b) && (b - a + 1) == zs.length)
  | _, _ => false

/-- What an action is followed for: what to say of each state that it gives, how much work that is for the
kernel, and whether it still holds of another term. -/
structure Goal (δ : Type) where
  land : Ctx → Sv → Make (Case δ)
  weight : δ → Nat
  holds : Ctx → Sv → Case δ → Make Bool

def entering : Goal Land where
  land := landing none
  weight := Land.weight
  holds := fun x s t => do
    let j ← job
    return lands j.c j.h (← j.frames.get).toList x s t

/-- Try one ordinary landing for every valuation of a returned map. Fall back to
the usual splits if a constraint or predicate needs correlations between cells. -/
def tabulatedStep (c : Context) (h : Hint) (x : Ctx) : Option (Cert Landing) := do
  guard c.steps.isEmpty
  let some (.ret e) := nth c.base.prog.acts c.base.next | none
  let (y, s) ← tabulate (tables c.base.prog h) x [h.shape] (budget - 2) e
  let .need _ := sev c.base.prog x.cube (budget - 2) [h.shape] e | none
  let .ok σ := fitting y.cube h.shape s (Array.replicate h.cube.doms.length none) | none
  let cells := (seating y.cube h.cube.doms σ).map (·.getD (.val (.bool false)))
  let yes := Why.case (.leaf ())
  let t := Land.keep (List.replicate (limits c).length yes) cells (List.replicate h.preds.length yes)
  guard (land c h [] y s t)
  return .done (.leaf t)

/-- The same of a successor beside its source, under step constraints. -/
def crossing : Goal Land where
  land := fun x p => do
    let some (_, [a, s]) := p.fields x.cube | stop "a step is no pair" x
    landing (some a) x s
  weight := Land.weight
  holds := fun x p t => do
    let j ← job
    return landsFrom j.c j.h (← j.frames.get).toList x p t

def Keep.weight : Keep → Nat
  | .same => 3
  | .all ts => 3 + (ts.map Total.weight).sum

/-- Why the step properties hold of a pair. -/
partial def keeping (x : Ctx) (s : Sv) : Make (Case Keep) := do
  let j ← job
  let some e := j.judged | stop "no step properties" x
  let some (_, [a, b]) := s.fields x.cube | stop "a step is no pair" x
  let same := x.cube.same sameDepth a b
  if let .ok true := same then return .leaf .same
  let mut ts := []
  for k in e.properties do
    match ← total .steps (some true) x budget [a, b] (.call k.pred [.var 0, .var 1]) with
    | some t => ts := ts ++ [t]
    | none =>
      -- A property may fail on a step that changes nothing, so ask first whether this one does.
      if let .need w := same then if let some m ← moveFor w then
        return ← .move m <$> (m.cases j.T x).mapM fun y => do
          match ← dead y with
          | some d => pure (.move d [])
          | none => keeping y s
      if let some t ← close x then return t.into
      stop s!"step property {k.name} is lost" x
  return .leaf (.all ts)

def judging : Goal Keep where
  land := keeping
  weight := Keep.weight
  holds := fun x s t => do
    let j ← job
    return edgeGoal j.T ((j.judged.map (·.properties)).getD []) x s t

section
variable {δ : Type} (g : Goal δ)

local instance valueEq : BEq V := ⟨V.same⟩
deriving instance BEq for Bit
deriving instance BEq for Sv

/-- A heavy landing with its cases taken before the action returns, so that they can go into pieces. The
state may then be another term: where a kid does not fit it, the search starts again. -/
partial def lifted (x : Ctx) (n : Nat) (env : List Sv) (a : Act) (prior : Sv) (l : Case δ) : Make (Cert (Case δ)) := do
  let j ← job
  if Case.weight g.weight l ≤ j.piece then return .done l
  let (.move m kids, .ret e, k + 1) := (l, a, n) | return .done l
  let ys := m.cases j.T x
  if ys.length != kids.length then return .done l
  let mut out : Array (Cert (Case δ)) := #[]
  for y in ys, kid in kids do
    if let some d ← dead y then
      out := out.push (.move d [])
      continue
    -- Moving a split before the return can make a symbolic comparison
    -- undecidable. Keep the original proof with the split after the return.
    let .ok s := sev (j.T .model) y.cube k env e | return .done l
    let kid ← if s == prior then pure kid
      else if ← g.holds y s kid then pure kid else g.land y s
    out := out.push (← lifted y n env a s kid)
  return .move m out.toList

partial def _root_.F0.V11.Sym.Case.splits {α} (i : Nat) : Case α → Bool
  | .leaf _ => false
  | .move m kids => (match m with | .split c => c == i && kids.length > 1 | _ => false) || kids.any (Case.splits i)

/-- Does the certificate go through the values of cell `i`? What a reason at its end asks does not count. -/
partial def _root_.F0.V11.Sym.Cert.splits {α} (i : Nat) : Cert (Case α) → Bool
  | .move m kids => (match m with | .split c => c == i && kids.length > 1 | _ => false) || kids.any (Cert.splits i)
  | .arms kids | .any kids | .cover kids => kids.any (Cert.splits i)
  | .fresh k | .maps k | .range k | .guard _ k => Cert.splits i k
  | .off | .hole _ => false
  | .done d => d.splits i

/-- A guard lookahead stops at a choice. Avoid splitting on bindings and
conditions just to find out that no path can reach another guard. Treat
calls conservatively and check pending continuations at the call site. -/
partial def mayGuard : Act → Bool
  | .require .. | .call .. => true
  | .let_ _ a => mayGuard a
  | .ite _ a b | .bind a b => mayGuard a || mayGuard b
  | .match_ _ _ arms => arms.any fun (_, _, a) => mayGuard a
  | .ret .. | .any .. | .arms .. | .unused => false

/-- Does the action, before it returns or branches, come to a guard that needs a certificate? The checker takes the
certificate of a guard for the first guard that it meets, so those before that one need one too, though they hold. This follows
the action as `acting` does and says nothing of a state, so what comes after that guard is not looked at twice. -/
partial def awaits (x : Ctx) (s : Stack) (n : Nat) (env : List Sv) (a : Act) : Make Bool := do
  let j ← job
  let T := j.T
  let k + 1 := n | return false
  let ev := sev (T .model) x.cube k env
  let split : Want → Make Bool := fun w => do
    let some m ← moveFor w | return false
    (m.cases T x).anyM fun y => do
      if (← dead y).isSome then return false
      awaits y s n env a
  let on := fun {α : Type} (r : Sx α) (go : α → Make Bool) => show Make Bool from match r with
    | .ok a => go a
    | .fault => pure false
    | .need w => split w
  match a with
  | .ret e => match s with
    | [] => return false
    | (m, env', b) :: s => on (ev e) fun v => awaits x s m (v :: env') b
  | .require e a =>
    let truth := fun (c : Cube) => (sev (T .model) c k env e).bind (Sv.truth c)
    match truth x.cube with
    | .ok true => awaits x s k env a
    | .ok false | .fault => return false
    | .need w => if ← count (← IO.mkRef j.guards) truth x then split w else return true
  | .let_ e a => on (ev e) fun v => awaits x s k (v :: env) a
  | .ite e a b => on ((ev e).bind (Sv.truth x.cube)) fun b' => awaits x s k env (if b' then a else b)
  | .call f args => on (sEvals ev args) fun vs => match nth (T .model).acts f with
    | some b => awaits x s k (sFrame vs []) b
    | none => return false
  | .bind a b => awaits x ((k, env, b) :: s) k env a
  | .match_ _ e arms =>
    on (ev e) fun v =>
      on (sSelect x.cube (sev (T .model) x.cube k) v env arms) fun
        | some (env', b) => awaits x s k env' b
        | none => pure false
  | .any .. | .arms .. | .unused => return false

/-- Does a condition that holds stay decided where this certificate goes on? The checker makes the moves at the front of a
certificate before it looks at the action, and what the facts gave before a case was taken they need not give after it. Below a
move the checker would also give the certificate of a later guard to this one. -/
partial def stays (T : Tables) (truth : Cube → Sx Bool) (x : Ctx) : Cert (Case δ) → Bool
  | .move m kids => ((m.cases T x).zip kids).all fun (y, kid) => stays T truth y kid
  | .guard .. => false
  | _ => match truth x.cube with | .ok b => b | _ => false

/-- Replay takes leading moves before evaluating an action input. A split can turn a cell
in a linear form into a constant, so a guard decided by a fact about the old form
may now need its own proof. Rebuild where replay no longer gets the same input. -/
partial def rebind {α : Type} [BEq α] (T : Tables) (eval : Cube → Sx α) (prior : α)
    (again : Ctx → Make (Cert (Case δ))) (x : Ctx) (t : Cert (Case δ)) : Make (Cert (Case δ)) := do
  match t with
  | .move m kids =>
    .move m <$> ((m.cases T x).zip kids).mapM fun (y, kid) => rebind T eval prior again y kid
  | _ =>
    if let .ok v := eval x.cube then
      if v == prior then return t
    again x

/-- Separate the finite cases of one comprehension row. A later row can read
different cells, so its splits need not repeat the work of this one. -/
partial def rowCases (ev : Cube → Sx (List Item)) (c : Cube) : StateT Nat Option (Case (List V)) := do
  guard ((← get) > 0)
  modify (· - 1)
  match ev c with
  | .ok xs =>
    let some vs := xs.mapM (fun | (.lit true, s) => s.known c | _ => none) | failure
    return .leaf vs
  | .need (.split i) | .need (.mark i _) =>
    let some ds := c.casesOf i | failure
    guard (ds.length > 1)
    return .move (.split i) (← ds.mapM fun d => rowCases ev d.2)
  | _ => failure

/-- Follow a row in the cases already taken for earlier rows. Only ordinary
finite cells occur here, so a split fixes exactly one cell in domain order. -/
partial def followRow (root c : Cube) : Case (List V) → Sx (List V)
  | .leaf vs => .ok vs
  | .move (.split i) kids => Id.run do
    let some v := c.value i | return .need (.split i)
    let some (.fin vs) := nth root.doms i | return .need .stuck
    let some child := nth kids (vs.findIdx fun w => w.same v) | return .need .stuck
    return followRow root c child
  | _ => .need .stuck

/-- A map or set returned over a fixed sequence of values. Make the cases
lazily within this return only. Keep row order and use the ordinary operators
for duplicate keys and set normalization. -/
def returnRows (p : Prog) (root : Cube) (env : List Sv) (limit fuel : Nat) (e : Core)
    (wrap : Sv → Sv := id) : Option (Cube → Sr) :=
  match fuel, e with
  | n + 1, .con t [a] => returnRows p root env limit n a (fun s => wrap (.con t [s]))
  | n + 2, .op op [.collect d b] => do
    let finish ← match op with
      | .toMap => some sToMap
      | .toSet => some sToSet
      | _ => none
    guard (root.facts.isEmpty && root.doms.all fun | .fin _ => true | _ => false)
    let .ok ss := sElements root (sev p root n env d) | none
    guard (ss.all fun | .val _ => true | _ => false)
    let rows := ss.map fun s => Thunk.mk fun _ =>
      let args := s :: env
      let row := fun c => sRow c (fun d => sev p d n args b) ((sinterp p c n).test args b) (.lit true)
      (rowCases row root).run' limit
    return fun c => Id.run do
      let mut rev := []
      for r in rows do
        let some tree := r.get | return .need .stuck
        match followRow root c tree with
        | .ok vs => rev := vs.reverse ++ rev
        | .need w => return .need w
        | .fault => return .fault
      return (finish c [.val (.list rev.reverse)]).bind fun s => .ok (wrap s)
  | _, _ => none

/-- A single return, possibly behind bindings and guards, with no further choices. -/
private def singleReturn : Act → Bool
  | .ret _ => true
  | .let_ _ a | .require _ a => singleReturn a
  | _ => false

/-- Try to share a step across enabled guard values. Follow decided bindings as
in `acting`. Allow one small choice without exploring its arms here: the trial
must still prove every arm and is discarded if it splits the guard cell. -/
private def shareable (p : Prog) (c : Cube) (fresh : Nat) (env : List Sv) : Nat → Act → Bool
  | n + 1, .ret e => (sev p c n env e matches .ok _)
  | n + 1, .let_ e a =>
    match sev p c n env e with
    | .ok v => shareable p c fresh (v :: env) n a
    | _ => false
  | n + 1, .require e a =>
    match (sev p c n env e).bind (Sv.truth c) with
    | .ok true => shareable p c fresh env n a
    | _ => false
  | n + 1, .any d a =>
    singleReturn a && match sElements c (sev p c n env d) with
      | .ok ss => !ss.isEmpty && ss.length ≤ fresh
      | _ => false
  | _, _ => false

/-- Restore frames and the diagnostic when choosing another certificate. -/
private def saveStart : Make (IO Unit) := do
  let j ← job
  let (frames, known, failed) := (← j.frames.get, ← j.known.get, ← j.failed.get)
  return do
    j.frames.set frames
    j.known.set known
    j.failed.set failed

/-- A binding such as a union may ask for an old membership bit only
because the new set is still symbolic. Prefer the fresh cell when each
choice decides the binding without asking about the old state. -/
private def choiceFirst (p : Prog) (y : Ctx) (cell : Nat) (args : List Sv) (vs : List V)
    (fuel : Nat) (a : Act) : Bool := Id.run do
  let (m + 1, .let_ e _) := (fuel, a) | return false
  let bind := fun c => sev p c m args e
  let .need (.split i) := bind y.cube | return false
  return i < cell && vs.all (fun v => bind (y.cube.fix cell v) matches .ok _)

partial def acting (x : Ctx) (s : Stack) (n : Nat) (env : List Sv) (a : Act)
    (saved : Option (Cube → Sr) := none) : Make (Cert (Case δ)) := do
  let j ← job
  let T := j.T
  let k + 1 := n | stop "fuel" x
  let ev := sev (T .model) x.cube k env
  -- Prepare rows only when the ordinary return needs a split. At a symbolic
  -- leaf, or if a row could not be decided, ask the original evaluator.
  let (result, rows) := match a, saved with
    | .ret e, none =>
      let r := ev e
      let rows := match r with
        | .need (.split _) | .need (.mark ..) => returnRows (T .model) x.cube env j.limit k e
        | _ => none
      (r, rows)
    | .ret e, some f => match f x.cube with
      | .need (.split i) => (.need (.split i), saved)
      | .ok v => (if x.cube.doms.all (fun | .fin [_] => true | _ => false) then .ok v else ev e, none)
      | _ => (ev e, none)
    | _, _ => (.fault, none)
  let closed : String → Make (Cert (Case δ)) := fun what => do
    match ← close x with
    | some t => pure (Case.cert t)
    | none => stop what x
  let branch : Want → String → Make (Cert (Case δ)) := fun w what => do
    let some m ← moveFor w | closed s!"stuck: {what}"
    let kids ← (m.cases T x).mapM fun y => do
      match ← dead y with
      | some d => pure (.move d [])
      | none => acting y s n env a rows
    pure (.move m kids)
  let into := fun (what : String) (go : Make (Cert (Case δ))) =>
    withReader (fun j => { j with trail := what :: j.trail }) go
  let shown := fun (s : Sv) => (enc s).compress
  let on := fun {α : Type} (r : Sx α) (what : String) (go : α → Make (Cert (Case δ))) =>
    show Make (Cert (Case δ)) from match r with
    | .ok a => go a
    | .fault => closed s!"{what} faults"
    | .need w => branch w what
  -- The checker consumes no certificate node for these actions. Re-evaluate
  -- their inputs after any moves that the continuation puts at the front.
  let resume := fun {α : Type} [BEq α] (eval : Cube → Sx α) (v : α) (go : Make (Cert (Case δ))) => do
    let kid ← go
    let .move .. := kid | return kid
    rebind T eval v (fun y => acting y s n env a) x kid
  let term := fun (e : Core) (c : Cube) => sev (T .model) c k env e
  match a with
  | .ret e => on result "result" fun v => match s with
    | [] => do lifted g x n env a v (← g.land x v)
    | (m, env', b) :: s => resume (term e) v (acting x s m (v :: env') b)
  | .require e a =>
    let truth := fun (c : Cube) => (sev (T .model) c k env e).bind (Sv.truth c)
    let apart : Unit → Make (Cert (Case δ)) := fun _ => do
      let some t ← total .model none x k env e | stop "a guard may fault" x
      let (ms, y) := explode T (x.assume ⟨.model, k, env, e, true⟩) 0
      match ← dead y with
      | some d => pure (.guard t (ms.foldr (fun m c => .move m [c]) (.move d [])))
      | none =>
        let kid ← acting y s k env a
        pure (.guard t (ms.foldr (fun m c => .move m [c]) kid))
    match truth x.cube with
    | .ok true =>
      let certified : Unit → Make (Cert (Case δ)) := fun _ =>
        .guard .leaf <$> acting (x.assume ⟨.model, k, env, e, true⟩) s k env a
      if mayGuard a || s.any (fun (_, _, b) => mayGuard b) then
        if ← awaits x s k env a then return ← certified ()
      let kid ← acting x s k env a
      if stays T truth x kid then pure kid else certified ()
    | .ok false => pure .off
    | .fault => closed s!"a guard faults in the {j.phase} obligation"
    | .need w =>
      unless ← count (← IO.mkRef j.guards) truth x do return ← apart ()
      -- Prove the guard total separately and try its continuation once
      -- under the hypothesis. Keep the ordinary split if the continuation
      -- needs that cell or the shared proof fails.
      if let .split i := w then
        if j.phase == "step" && s.isEmpty && shareable (T .model) x.cube j.fresh env k a then
          let enabled := ((Move.split i).cases T x).countP fun y => truth y.cube matches .ok true
          if enabled > 1 then
            let reset ← saveStart
            let divided ← IO.mkRef none
            let shared ← try
              some <$> withReader (fun j : Job => { j with divided }) (apart ())
            catch _ => pure none
            if let some t := shared then
              if !t.splits i then return t
            reset
      branch w "guard"
  | .let_ e a =>
    let r := ev e
    if let .need (.ask _) := r then
      if let some cs := minimumCases (T .model) x k env e then
        return ← .any <$> cs.mapM fun (y, v) => do
          match ← dead y with
          | some d => pure (.move d [])
          | none => acting y s k (v :: env) a
    on r "binding" fun v => resume (term e) v (acting x s k (v :: env) a)
  | .ite e a b =>
    let test := fun c => (term e c).bind (Sv.truth c)
    on (test x.cube) "condition" fun choice => resume test choice (acting x s k env (if choice then a else b))
  | .any d a =>
    if j.sets && x.cube.doms.isEmpty && x.hyps.isEmpty && isSet d then
      if let some found := cover (T .model) deep x.cube [] k env d then
        return ← .cover <$> found.fams.zipIdx.mapM fun (f, i) =>
          into s!"kind {i}" (acting ⟨f.cube, []⟩ s k (f.term :: env) a)
    let maps := match k, d with
      | m + 1, .op .maps args => match sEvals (sev (T .model) x.cube m env) args with
        | .ok [ks, vs] => match values x.cube ks, values x.cube vs with
          | some ks, some vs => some (ks, vs)
          | _, _ => none
        | _ => none
      | _, _ => none
    match maps with
    | some (ks, vs) =>
      let y := x.add (ks.map fun _ => .fin vs)
      .maps <$> acting y s k (.list (entries x.cube.doms.length ks) :: env) a
    | none =>
    let interval := fun u v => do
      let y := x.between u v
      let kid ← match ← dead y with
        | some d => pure (.move d [])
        | none => acting y s k (.cell x.cube.doms.length :: env) a
      pure (Cert.range kid)
    let domain := ev d
    let elements := sElements x.cube domain
    if let .need w := elements then
      -- An optional member only requires its own presence. Fall back to
      -- ordinary splits if the body needs a more precise domain.
      if j.phase == "step" then
        if let some rows := choiceRows x.cube domain then
          let reset ← saveStart
          let divided ← IO.mkRef none
          try
            let kids ← withReader (fun j : Job => { j with divided }) do
              rows.mapM fun (bit, e) => do
                let y := x.chosen bit
                match ← dead y with
                | some d => pure (.move d [])
                | none => into s!"element {shown e}" (acting y s k (e :: env) a)
            return .any kids
          catch _ => reset
      if let (none, some (u, v)) := (moveOf w, rangeOf (T .model) x.cube k env d) then return ← interval u v
    on elements "domain" fun ss => match knowns x.cube ss with
      | some vs => do
        let cell := x.cube.doms.length
        let whole : Make (Cert (Case δ)) := do
          let y := x.add [.fin vs]
          let args := Sv.cell cell :: env
          if j.phase == "step" && vs.length > 1 && choiceFirst (T .model) y cell args vs k a then
            let reset ← saveStart
            let divided ← IO.mkRef none
            try
              let kids ← withReader (fun j : Job => { j with divided }) do
                ((Move.split cell).cases T y).mapM fun z => acting z s k args a
              return .fresh (.move (.split cell) kids)
            catch _ => reset
          .fresh <$> acting y s k args a
        let listed := .any <$> ss.mapM fun e => into s!"element {shown e}" (acting x s k (e :: env) a)
        -- Keep a single finite cell when possible: general replay understands
        -- that certificate. Only replace a split on this choice itself.
        if j.opening && vs.length > j.fresh then
          if let some (u, v) := rangeOf (T .model) x.cube k env d then
            if u.ts.isEmpty && v.ts.isEmpty then
              let reset ← saveStart
              let finite ← whole
              if !finite.splits cell then return finite
              let restore ← saveStart
              reset
              try return ← interval u v catch _ =>
                restore
                return finite
        if vs.length > (if j.drawn && amounts j.named vs then 1 else j.fresh) then return ← whole
        -- A number with the same range as the map keys can still be data.
        -- Try it symbolically under the numeric policy. A real indexed
        -- access can ask for cases, in which case use the original list.
        let trial := j.drawn && (j.phase == "step" || j.phase == "edges") && amounts [] vs
        if (!j.opening && !trial) || vs.length < 2 then return ← listed
        if j.trial then return ← whole
        let reset ← saveStart
        let attempt := if trial then
            withReader (fun j : Job => { j with trial := true, limit := 0, guards := 0 }) whole
          else whole
        let found ← (try some <$> attempt catch _ => pure none : Make (Option (Cert (Case δ))))
        if let some t := found then if !t.splits cell then return t
        reset
        listed
      | none => .any <$> ss.mapM fun e => into s!"element {shown e}" (acting x s k (e :: env) a)
  | .arms as => .arms <$> as.zipIdx.mapM fun (a, i) => into s!"arm {i}" (acting x s k env a)
  | .call f args => on (sEvals ev args) "arguments" fun vs => match nth (T .model).acts f with
    | some b =>
      let go := into s!"action {f}" (acting x s k (sFrame vs []) b)
      if args.all (fun e => e matches .var _ | .lit _) then go else
        resume (fun c => sEvals (sev (T .model) c k env) args) vs go
    | none => stop "no such action" x
  | .bind a b => acting x ((k, env, b) :: s) k env a
  | .match_ part e arms => on (ev e) "scrutinee" fun v => do
    -- Compare the selected arm as well as its bound variables.
    let indexed := arms.zipIdx.map fun ((p, guard, _), i) => (p, guard, i)
    let select := fun c v => sSelect c (sev (T .model) c k) v env indexed
    on (select x.cube v) "pattern" fun r => match r with
      | some (env', i) => match nth arms i with
        | some (_, _, b) => resume (fun c => (term e c).bind (select c)) r (acting x s k env' b)
        | none => stop "no arm" x
      | none => if part then pure .off else stop "no arm" x
  | .unused => stop "unused" x
end

/-! ## Paths -/

/-- A term and every term in it. -/
partial def _root_.F0.V11.Sym.Sv.subterms (s : Sv) : List Sv :=
  s :: match s with
    | .con _ ss | .list ss | .pick _ ss => ss.flatMap Sv.subterms
    | _ => []

/-- The terms for these keys, if this is a map from them. -/
def termsAt (ks : List V) : Sv → Option (List Sv)
  | .list es => if es.length != ks.length then none else (es.zip ks).mapM fun
    | (.con _ [.val k, s], k') => if k.same k' then some s else none
    | (.val (.con _ [k, v]), k') => if k.same k' then some (.val v) else none
    | _ => none
  | .val (.list es) => if es.length != ks.length then none else (es.zip ks).mapM fun
    | (.con _ [k, v], k') => if k.same k' then some (.val v) else none
    | _ => none
  | _ => none

/-- The first path whose end satisfies `ok`. `wants` collects what kept a path from being followed. A choice that
no single value makes may be one of the terms `near`, which are parts of the end that is looked for. -/
partial def path (p : Prog) (c : Cube) (wants : IO.Ref (List Want)) (left : IO.Ref Nat) (ok : Sv → Sx Bool)
    (s : Stack) (n : Nat) (env : List Sv) (a : Act) (sets : Bool := false) (near : List Sv := [])
    (initial : Bool := false) :
    IO (Option (List Pick)) := do
  if (← left.get) == 0 then return none
  left.modify (· - 1)
  let k + 1 := n | return none
  let go := fun s n env a => path p c wants left ok s n env a sets near initial
  let ev := sev p c k env
  let on := fun {α} (r : Sx α) (f : α → IO (Option (List Pick))) => match r with
    | .ok a => f a
    | .fault => pure none
    | .need w => do wants.modify (fun ws => if ws.any (sameWant w) then ws else ws ++ [w]); pure none
  match a with
  | .ret e => on (ev e) fun v => match s with
    | [] => on (ok v) fun t => pure (if t then some [] else none)
    | (m, env', b) :: s => go s m (v :: env') b
  | .require e a => on ((ev e).bind (Sv.truth c)) fun b => if b then go s k env a else pure none
  | .let_ e a => on (ev e) fun v => go s k (v :: env) a
  | .ite e a b => on ((ev e).bind (Sv.truth c)) fun t => go s k env (if t then a else b)
  | .any d a =>
    if sets && isSet d then
      if let some found := cover p deep c [] k env d then
        for (v, i) in found.has.zipIdx do
          if let some ps ← go s k (.val v :: env) a then return some (.member i :: ps)
        return none
    if let (m + 1, .op .maps args) := (k, d) then
      if let .ok [ks, vs] := sEvals (sev p c m env) args then
        if let (some ks, some vs) := (values c ks, values c vs) then
          for t in near do
            let some ts := termsAt ks t | continue
            let some m := termMap p c k env d ts | continue
            if let some ps ← go s k (m :: env) a then return some (.terms ts :: ps)
          -- Visit the product in the same order as choices, without building
          -- every map before trying the first. The last key changes fastest.
          let count := vs.length ^ ks.length
          if count > mostMaps || (!near.isEmpty && count > 64) then return none
          for i in [:count] do
            if (← left.get) == 0 then return none
            let (_, is) := ks.foldl (fun (n, is) _ => (n / vs.length, n % vs.length :: is)) (i, [])
            let some v := pickMap p c k env d is | continue
            if let some ps ← go s k (.val v :: env) a then return some (.map is :: ps)
          return none
    -- Witness nonemptiness in the original order, without constructing
    -- the entire range to justify a single index in the kernel.
    if initial then
      if let some (u, v) := rangeOf p c k env d then
        if u.ts.isEmpty && v.ts.isEmpty then
          for i in [0:(v.k + 1 - u.k).toNat] do
            if (← left.get) == 0 then return none
            let t := Sv.val (.int (u.k + i))
            if let some ps ← go s k (t :: env) a then return some (.within t :: ps)
          return none
    let elements := sElements c (ev d)
    if let .need w := elements then
      if let (none, some (u, v)) := (moveOf w, rangeOf p c k env d) then
        for t in [u.term, v.term] ++ near do
          if inRangeOf p c k env d t then
            if let some ps ← go s k (t :: env) a then return some (.within t :: ps)
        -- It has none if this holds and no pick ends well, or if it is empty.
        return ← on (c.le u v) fun _ => pure none
    on elements fun ss => do
      for (e, i) in ss.zipIdx do
        if let some ps ← go s k (e :: env) a then return some (.at i :: ps)
      if let some vs := knowns c ss then
        for t in near do
          if (t.known c).isSome || !c.inDom [] (.fin vs) t then continue
          if let some ps ← go s k (t :: env) a then return some (.term t :: ps)
      return none
  | .arms as => do
    for (a, i) in as.zipIdx do
      if let some ps ← go s k env a then return some (.at i :: ps)
    return none
  | .call f args => on (sEvals ev args) fun vs => match nth p.acts f with
    | some b => go s k (sFrame vs []) b
    | none => pure none
  | .bind a b => go ((k, env, b) :: s) k env a
  | .match_ _ e arms => on (ev e) fun v => on (sSelect c (sev p c k) v env arms) fun
    | some (env', b) => go s k env' b
    | none => pure none
  | .unused => pure none

/-- Every value of cell `i` has a successor or is impossible. If not, what the paths lack beside that cell. -/
def settled (x : Ctx) (i : Nat) : Make (Except (List Want) (Case Live)) := do
  let j ← job
  let p := j.c.base
  let mut out := []
  let mut lacks := []
  let mut all := true
  for y in (Move.split i).cases j.T x do
    if let some d ← dead y then
      out := .move d [] :: out
      continue
    let wants ← IO.mkRef []
    let found ← path p.prog y.cube wants (← IO.mkRef 100000) (fun _ => .ok true) [] budget [j.h.shape]
      (.call p.next [.var 0])
    match found with
    | some ps => out := .leaf (.pick ps) :: out
    | none =>
      all := false
      lacks := lacks ++ (← wants.get)
  return if all then .ok (.move (.split i) out.reverse) else .error lacks

/-- A step made only of source cases and returns needs no choices. The step checker
takes these moves before running the action, so `follow` can run it in the same cases
with an empty path. A guard or an off branch need not give a successor. -/
partial def liveOfStep : Cert (Case Land) → Option (Case Live)
  | .done _ => some (.leaf (.pick []))
  | .move m kids => (kids.mapM liveOfStep).map (.move m)
  | _ => none

/-- Only that the action runs through. -/
def running : Goal Unit where
  land := fun _ _ => pure (.leaf ())
  weight := fun _ => 3
  holds := fun _ _ _ => pure true

/-- Every case has a successor, or `terminal` holds there. -/
partial def living (x : Ctx) (step : Option (Cert (Case Land)) := none) : Make (Case Live) := do
  let j ← job
  let p := j.c.base
  let wants ← IO.mkRef []
  let found ← path p.prog x.cube wants (← IO.mkRef 100000) (fun _ => .ok true) [] budget [j.h.shape]
    (.call p.next [.var 0])
  if let some ps := found then return .leaf (.pick ps)
  if let some f := p.terminal then
    match (sev p.prog x.cube budget [j.h.shape] (.call f [.var 0])).bind (Sv.truth x.cube) with
    | .ok true => return .leaf (.terminal (.case (.leaf ())))
    | .need w => wants.modify (· ++ [w])
    | _ => pure ()
  -- Prefer a single path or terminal proof above. Only the unpaired step
  -- starts with exactly the action and fuel used for the live duty.
  if j.c.steps.isEmpty then
    if let some t := step.bind liveOfStep then return t
  -- Where cells have marks, ask of one cell after the other whether it is among values that all have a
  -- successor. If there is no such mark, first ask what the paths lack beside these cells.
  let mut asked := []
  for w in ← wants.get do
    let .split i := w | continue
    for (d, k) in x.cube.doms.zipIdx do
      let .mark s _ := d | continue
      if s != i || (x.cube.value k).isSome then continue
      let some [yes, no] := (Move.split k).open j.T x | continue
      if (← dead yes).isSome then continue
      match ← settled yes i with
      | .ok t =>
        let rest ← match ← dead no with
          | some d => pure (.move d [])
          | none => living no
        return .move (.split k) [t, rest]
      | .error ws => asked := asked ++ ws
  let others := asked.filterMap fun w => match w with
    | .split i => match nth x.cube.doms i with
      | some (.fin vs) => if vs.length ≤ 2 then moveOf w else none
      | _ => none
    | w => moveOf w
  if let some m := often others then
    return .move m (← (m.cases j.T x).mapM fun y => do match ← dead y with
      | some d => pure (.move d [])
      | none => living y)
  let mut best : Option (Nat × Move × List (Ctx × Option Move)) := none
  for w in ← wants.get do
    let some m := moveOf w | continue
    let kids ← (m.cases j.T x).mapM fun y => do pure (y, ← dead y)
    let alive := (kids.filter (·.2.isNone)).length
    if (best.map fun b => decide (alive < b.1)).getD true then best := some (alive, m, kids)
  match best with
  | none => match ← close x with
    | some t => pure (Case.into t)
    | none => do
      -- A path also ends at a fault, and a state where the action faults is no deadlock. Run the action
      -- from this frame alone, as a step obligation does: it stops at a fault.
      let _ ← withReader (fun j => { j with phase := "step" }) <|
        acting running x [] budget [j.h.shape] (.call p.next [.var 0])
      stop "a deadlock" x
  | some (_, m, kids) => .move m <$> kids.mapM fun (y, d) => match d with
    | some d => pure (.move d [])
    | none => living y

def Live.weight : Live → Nat
  | .pick ps => 10 + ps.length
  | .terminal w => 10 + Why.weight w

def Live.asks : Live → List Move
  | .pick _ => []
  | .terminal w => Why.asks w

def Own.weight : Own → Nat
  | .range t => Case.weight (fun _ => 3) t
  | .live t => Case.weight Live.weight t
  | .inv w => Why.weight w

/-- Presence bits for a prefix of slots, as opposed to individual membership bits. -/
partial def lengthCells : Sv → List Nat
  | .pick gs xs => if keyedEntries xs || (taggedLayout xs).isSome || xs.all (· matches .val _) then []
    else gs.filterMap fun | .cell i => some i | _ => none
  | .con _ xs | .list xs => xs.flatMap lengthCells
  | _ => []

/-- A proof by evaluation and moves alone. Such moves can be taken outside a call on the unchanged
state. No assumption from inside a conditional is available outside it. -/
partial def byCases : Total → Option (Case Unit)
  | .leaf => some (.leaf ())
  | .move m kids => (kids.mapM byCases).map (.move m)
  | _ => none

/-- Both sides of a conjunction and each instance of a quantifier have
separate proofs. Keep alternatives under a case split together. -/
private partial def conjunctQuestions : Total → List (List Move)
  | .call t | .let_ t | .flip t | .match_ t => conjunctQuestions t
  | .each ts => ts.flatMap conjunctQuestions
  | .know _ a b => conjunctQuestions a ++ conjunctQuestions b
  | t => [Total.asks t]

/-- Splitting a local cell outside the assertion repeats every unrelated
proof. Prefer a question that occurs in several parts, counting it only
once per part however many branches inside that part ask it. -/
private def sharedQuestion (w : Why) : Option Move := do
  let .parts t := w | none
  let parts := conjunctQuestions t
  guard (parts.length > 1)
  let mut questions := #[]
  for part in parts do
    let mut seen : Std.HashSet String := {}
    for m in part do
      let key := (enc m).compress
      if seen.contains key then continue
      seen := seen.insert key
      questions := questions.push m
  often questions.toList 2

/-- Select the same finite case wherever a proof asks about this cell.
A mark can narrow a domain below a split, so this is only a candidate. -/
private partial def selectCase (i choice : Nat) : Total → Total
  | .leaf => .leaf
  | .move m kids =>
    if (match m with | .split k => i == k | _ => false) then kids[choice]?.getD (.move m kids)
    else .move m (kids.map (selectCase i choice))
  | .each ts => .each (ts.map (selectCase i choice))
  | .flip t => .flip (selectCase i choice t)
  | .call t => .call (selectCase i choice t)
  | .let_ t => .let_ (selectCase i choice t)
  | .match_ t => .match_ (selectCase i choice t)
  | .cond c a b => .cond (selectCase i choice c) (selectCase i choice a) (selectCase i choice b)
  | .know r c a => .know r (selectCase i choice c) (selectCase i choice a)

/-- Recheck a restricted proof in the actual child context before using it.
If a witness no longer applies, leave proof search to the ordinary writer. -/
def reuseCase (j : Job) (f : Nat) (y : Ctx) (i choice : Nat) (t : Total) : Option Why := do
  guard (!j.learns)
  let w := Why.parts (selectCase i choice t)
  -- Search again for a smaller proof before committing to more splits.
  guard (Why.weight w ≤ j.piece)
  -- Recompute arithmetic cases. The smaller domain can settle a
  -- comparison or remove an enumeration of integer values.
  guard ((Why.asks w).all fun
    | .split k => match nth y.cube.doms k with
      | some (.fin vs) => !vs.all isInt
      | _ => false
    | _ => false)
  guard (w.check j.T [] y .model f true j.h.shape)
  return w

/-- An invariant of the model, in cases if the whole is too much for one theorem. -/
partial def owningOne (f : Nat) (x : Ctx) : Make (Case Own) := do
  let j ← job
  let branch (m : Move) (ys : List Ctx) (proof : Option Why := none) : Make (Case Own) := do
    return Case.move m (← ys.zipIdx.mapM fun (y, k) => do
      match ← dead y with
      | some d => pure (.move d [])
      | none =>
        let candidate := match m, proof with
          | .split i, some (.parts t) => reuseCase j f y i k t
          | _, _ => none
        match candidate with
        | some w => pure (.leaf (.inv w))
        | none => owningOne f y)
  -- A predicate already proved at starts and preserved by the step needs no length cases.
  if let some i := x.hyps.findIdx? fun h => h.says j.T x.cube .model f true j.h.shape then
    return .leaf (.inv (.hyp i))
  -- When evaluation needs the length, share the split across the parts of this assertion.
  let lengths := lengthCells j.h.shape
  if !lengths.isEmpty then
    let ev := sev j.c.base.prog x.cube budget [j.h.shape] (.call f [.var 0])
    if let .need (.split i) := ev.bind (Sv.truth x.cube) then
      if lengths.contains i then
        let ys := (Move.split i).cases j.T x
        if ys.length > 1 then return ← branch (.split i) ys
  let some w ← whyTrue x .model f j.h.shape none none | do
    j.missing f
    stop s!"invariant {f} does not follow" x
  if let .case t := w then return t.map fun _ => .inv (.case (.leaf ()))
  if Why.weight w ≤ j.piece then return .leaf (.inv w)
  if let .parts (.call t) := w then
    if let some tree := byCases t then return tree.map fun _ => .inv (.case (.leaf ()))
  let some m := ((sharedQuestion w).orElse fun _ => often (Why.asks w)) | return .leaf (.inv w)
  let ys := m.cases j.T x
  if ys.length < 2 then return .leaf (.inv w)
  branch m ys (some w)

/-- What the state of the hint owes by itself, in the order of `duties`. -/
def owning (x : Ctx) (step : Option (Cert (Case Land)) := none) : Make (List (Case Own)) := do
  let j ← job
  let p := j.c.base
  let range ← if p.bounded then
      let some t ← casesUpTo j.limit (fun c => sWithin p.prog.defs c typeDepth p.state j.h.shape) x
        | stop "the range check" x
      pure t
    else pure (.leaf ())
  let live ← if p.deadlock && !(step.isSome && returns p) then living x step else pure (.leaf (.pick []))
  let invs ← p.invariants.mapM (owningOne · x)
  let all := range.map (fun _ => .range (.leaf ())) :: live.map (.live ∘ .leaf) :: invs
  if j.log then (← IO.getStderr).putStrLn s!"own: {all.map (Case.weight Own.weight)}"
  pure all

/-! ## Requests -/

partial def Two.weight : Two → Nat
  | .plain => 3
  | .same _ t | .apart _ _ t => 5 + Case.weight (fun _ => 4) t
  | .parts ks | .each ks => 2 + (ks.map Two.weight).sum
  | .call k => 2 + Two.weight k

partial def Two.asks : Two → List Move
  | .plain => []
  | .same _ t | .apart _ _ t => Case.asks (fun _ => []) t
  | .parts kids | .each kids => kids.flatMap Two.asks
  | .call kid => Two.asks kid

partial def leavesOf {α} (T : Tables) (x : Ctx) : Case α → List Ctx
  | .leaf _ => [x]
  | .move m kids => ((m.cases T x).zip kids).flatMap fun (y, t) => leavesOf T y t

/-- The tree with a refutation in the place of each leaf that `drop` takes. `none` if one of them has none. -/
partial def without (drop : Ctx → Bool) (x : Ctx) : Case Unit → Make (Option (Case Unit))
  | .leaf _ => do if drop x then pure ((← close x).map Case.into) else pure (some (.leaf ()))
  | .move m kids => do
    let mut out := []
    for (y, t) in (m.cases (← job).T x).zip kids do
      let some t ← without drop y t | return none
      out := t :: out
    return some (.move m out.reverse)

/-- An expression in two environments, with the context and the terms that its certificate gives. -/
abbrev Pairing := Two × Ctx × Sv × Sv

/-- New cells for values that are known in each case. -/
def celled (q : Prog) (x : Ctx) (n : Nat) (ea eb : List Sv) (e : Core) : Make (Option Pairing) := do
  let j ← job
  let values : Cube → Sx (V × V) := fun c =>
    let one := fun (env : List Sv) => (sev q c n env e).bind fun s => match s.known c with
      | some v => .ok v
      | none => undecided c [s]
    (one ea).bind fun v => (one eb).bind fun w => .ok (v, w)
  let some first ← casesUpTo j.limit (fun c => (values c).bind fun _ => .ok true) x (prune := true) | return none
  let pairs := fun (t : Case Unit) => (leavesOf j.T x t).foldl (init := ([] : List (V × V))) fun vs y =>
    match values y.cube with
    | .ok (v, w) => if vs.any (fun (v', w') => v.same v' && w.same w') then vs else vs ++ [(v, w)]
    | _ => vs
  -- The new cells forget which cases they come from. So what the hypotheses rule out has to go before: first the
  -- values that differ, and if some of them stay, those that do not.
  let mut t := first
  let (less, more) := (pairs t).partition fun (v, w) => !v.same w
  if !less.isEmpty && !(less.length + more.length == 1) then
    let mut kept := 0
    for (v, w) in less ++ more do
      if v.same w && kept == 0 then break
      let drop := fun (y : Ctx) => match values y.cube with
        | .ok (v', w') => v.same v' && w.same w'
        | _ => false
      match ← without drop x t with
      | some t' => t := t'
      | none => kept := kept + 1
  let vs := pairs t
  let i := x.cube.doms.length
  let (a, b) := (Dom.fin (F0.V11.toSet (vs.map (·.1))), Dom.fin (F0.V11.toSet (vs.map (·.2))))
  return some (if vs.all fun (v, w) => v.same w then (.same a t, x.add [a], .cell i, .cell i)
    else (.apart a b t, x.add [a, b], .cell i, .cell (i + 1)))

/-- The parts of an expression that the evaluator does not give get cells, the smallest that can. -/
partial def pairing (q : Prog) (x : Ctx) (n : Nat) (ea eb : List Sv) (e : Core) : Make (Option Pairing) := do
  if let (.ok a, .ok b) := (sev q x.cube n ea e, sev q x.cube n eb e) then return some (.plain, x, a, b)
  let k + 1 := n | return none
  let parts := fun (args : List Core) (make : Cube → List Sv → List Sv → Option (Sv × Sv)) => do
    let mut (y, ts, as, bs) := (x, [], [], [])
    for e in args do
      let some (t, z, a, b) ← pairing q y k ea eb e | return none
      (y, ts, as, bs) := (z, ts ++ [t], as ++ [a], bs ++ [b])
    return (make y.cube as bs).map fun (a, b) => (Two.parts ts, y, a, b)
  let inner : Option Pairing ← match e with
    | .con i args => parts args fun _ as bs => some (.con i as, .con i bs)
    | .list args => parts args fun _ as bs => some (.list as, .list bs)
    | .op o args => parts args fun c as bs => match sapply c o as, sapply c o bs with
      | .ok a, .ok b => some (a, b)
      | _, _ => none
    | .call f args => match sEvals (sev q x.cube k ea) args, sEvals (sev q x.cube k eb) args, nth q.funcs f with
      | .ok as, .ok bs, some b => do
        pure ((← pairing q x k (sFrame as []) (sFrame bs []) b).map fun (t, r) => (.call t, r))
      | _, _, _ => pure none
    | .collect d b => match sElements x.cube (sev q x.cube k ea d), sElements x.cube (sev q x.cube k eb d) with
      | .ok ss, .ok us => do
        if ss.length != us.length then return none
        let mut (y, ts, as, bs) := (x, [], [], [])
        for (s, u) in ss.zip us do
          let some (t, z, a, b) ← pairing q y k (s :: ea) (u :: eb) b | return none
          let (some a, some b) := (a.elems z.cube, b.elems z.cube) | return none
          (y, ts, as, bs) := (z, ts ++ [t], as ++ a, bs ++ b)
        pure (some (.each ts, y, .list as, .list bs))
      | _, _ => pure none
    | _ => pure none
  if inner.isSome then return inner
  celled q x n ea eb e

/-- The greatest number, up to its sign, in the pattern of the images. -/
def imageRoom : Int := 2 ^ 31

/-- The cells of an image in the pattern, or what to ask first. -/
def seatIn (c : Cube) (p : Image) (a : Sv) : Sx (List Sv) :=
  (fitting c p.shape a (Array.replicate p.cube.doms.length none)).bind fun σ =>
    let cells := (seating c p.cube.doms σ).map (·.getD (.val (.bool false)))
    if c.seats cells p.cube && c.fits cells p.shape a then .ok cells else
      match p.cube.facts.findSome? fun f => (c.formOf cells f.k f.ts).filter (!c.entails ·) with
      | some y => if c.entails y.neg then .fault else .need (.ask y)
      | none => undecided c cells

/-- The cases of a context in which one of these is decided, the one that leaves the fewest open. -/
def narrowed (x : Ctx) (ws : List Want) : Make (Option (Move × List (Ctx × Option Move))) := do
  let T := (← job).T
  let mut best : Option (Nat × Move × List (Ctx × Option Move)) := none
  for w in ws do
    let some m ← moveFor w | continue
    let some ys := m.open T x | continue
    let kids ← ys.mapM fun y => do pure (y, ← dead y)
    let alive := (kids.filter (·.2.isNone)).length
    if (best.map fun b => decide (alive < b.1)).getD true then best := some (alive, m, kids)
  return best.map (·.2)

/-- A case without a step of the spec, and the questions that led to it, first one first. -/
abbrev Lost := Ctx × List Move

/-- How the spec gets from an image `a` to `b`, or to `b` from nothing: the image stays, or a path of `act`. -/
partial def leading (left : IO.Ref Nat) (lost : IO.Ref (Option Lost)) (trail : List Move) (p : Prog) (env : List Sv) (act : Act)
    (a : Option Sv) (b : Sv) (x : Ctx) : Make (Option (Case How)) := do
  let same := match a with
    | some a => x.cube.same sameDepth a b
    | none => .ok false
  if let .ok true := same then return some (.leaf .same)
  let wants ← IO.mkRef (match same with | .need w => [w] | _ => [])
  if let some ps ← path p x.cube wants (← IO.mkRef 100000) (x.cube.same sameDepth · b) [] budget env act false b.subterms
    then return some (.leaf (.path ps))
  if (← left.get) == 0 then
    if (← lost.get).isNone then lost.set (some (x, trail.reverse))
    return none
  left.modify (· - 1)
  match ← narrowed x (← wants.get) with
  | none =>
    if let some t ← close x then return some t.into
    if (← lost.get).isNone then lost.set (some (x, trail.reverse))
    return none
  | some (m, kids) =>
    let mut out := []
    for (y, d) in kids do
      match d with
      | some d => out := .move d [] :: out
      | none =>
        let some t ← leading left lost (m :: trail) p env act a b y | return none
        out := t :: out
    return some (.move m out.reverse)

/-- The move is about the first `n` cells. -/
def _root_.F0.V11.Sym.Move.within (n : Nat) : Move → Bool
  | .split i => decide (i < n)
  | .ask a => a.ts.all (·.2 < n)
  | _ => false

/-- Without the cells that the images got, for a message about the states. -/
def Ctx.only (x : Ctx) (n : Nat) : Ctx :=
  ⟨⟨x.cube.doms.take n, x.cube.facts.filter fun a => a.ts.all (·.2 < n)⟩, x.hyps⟩

/-- Cases of the context in which both images are known well enough for `go`. The cells of the images forget what they
have to do with the cells of the state. So if `go` finds nothing, the images are made again in the cases of the first
question that it had about the state. -/
partial def viewing {α} (what : String) (x : Ctx) (s t : Sv)
    (go : Two → Ctx → Sv → Sv → List Sv → Make (Except Lost α)) : Make (Case α) := do
  let j ← job
  let some (r, p) := j.request | stop "no request" x
  let map := Core.call r.map [.var 0]
  let closed := fun (what : String) => do
    match ← close x with
    | some t => pure t.into
    | none => stop what x
  let into := fun (m : Move) (kids : List (Ctx × Option Move)) => .move m <$> kids.mapM fun (y, d) => match d with
    | some d => pure (.move d [])
    | none => viewing what y s t go
  let retry := fun (ws : List Want) (what : String) => do
    match ← narrowed x ws with
    | none => closed what
    | some (m, kids) => into m kids
  let sourceQuestions := fun (_ : Unit) => [s, t].filterMap fun v =>
    match sev r.table x.cube budget [v] map with
    | .need w => some w
    | _ => none
  match ← pairing r.table x budget [s] [t] map with
  | none => retry (sourceQuestions ()) "the map has no value"
  | some (two, y, a, b) => match seatIn y.cube p b with
    | .ok cells => match ← go two y a b cells with
      | .ok l => pure (.leaf l)
      | .error (z, trail) =>
        let n := x.cube.doms.length
        match trail.find? (·.within n) with
        | some m => into m (← (m.cases j.T x).mapM fun y => do pure (y, ← dead y))
        | none => stop what (Ctx.only z n)
    | .need w =>
      -- A cell for a whole image can hide its fields. It exists only in y.
      -- Split the input that determines it and compute both images again.
      if let some (m, kids) ← narrowed x [w] then into m kids
      else retry (sourceQuestions ()) "an image does not fit the pattern"
    | .fault => closed "an image does not fit the pattern"

def found {α} (go : IO.Ref (Option Lost) → Make (Option α)) : Make (Except Lost α) := do
  let lost ← IO.mkRef none
  match ← go lost with
  | some t => return .ok t
  | none =>
    let some at_ ← lost.get | stop "a search without an end" ⟨⟨[], []⟩, []⟩
    return .error at_

def ruled {α} (x : Ctx) (s : Sv) (t : Case α)
    (check : Tables → Refined → Image → Ctx → Sv → Case α → Bool) : Make Bool := do
  let j ← job
  return match j.request with
    | some (r, p) => check j.T r p x s t
    | none => false

def seeing : Goal Seen where
  land := fun x s => viewing "no image" x s s fun two _ _ _ cells => pure (.ok ⟨two, cells⟩)
  weight := fun t => 10 + Two.weight t.two
  holds := fun x s t => ruled x s t seenGoal

def opening : Goal Opened where
  land := fun x s => viewing "a start that is none of the spec" x s s fun two y _ b cells => do
    let j ← job
    let some (r, _) := j.request | stop "no request" x
    let path ← found fun lost => do leading (← IO.mkRef j.limit) lost [] r.table [] (.call r.init []) none b y
    return path.map fun t => ⟨two, cells, t.map fun | .path ps => ps | .same => []⟩
  weight := fun t => 10 + Two.weight t.two + Case.weight (fun _ => 10) t.path
  holds := fun x s t => ruled x s t openedGoal

def moving : Goal Moved where
  land := fun x p => do
    let j ← job
    let some (r, _) := j.request | stop "no request" x
    let some (_, [s, t]) := p.fields x.cube | stop "a step is no pair" x
    viewing "a step that is none of the spec" x s t fun two y a b cells => do
      let how ← found fun lost => do
        leading (← IO.mkRef j.limit) lost [] r.table [a] (.call r.next [.var 0]) (some a) b y
      return how.map fun t => ⟨two, cells, t⟩
  weight := fun t => 10 + Two.weight t.two + Case.weight (fun _ => 10) t.how
  holds := fun x s t => ruled x s t movedGoal

/-! ## Pieces

The memory of the kernel grows with the certificate that it checks, so a large one is cut into pieces of
about the same weight, for as many processes as it takes. -/

section
variable {α : Type} (leaf : α → Nat)

partial def Cert.weight : Cert (Case α) → Nat
  | .move _ kids | .arms kids | .any kids | .cover kids => 3 + (kids.map Cert.weight).sum
  | .fresh k | .maps k | .range k => 3 + Cert.weight k
  | .guard t k => 3 + Total.weight t + Cert.weight k
  | .off => 1
  | .done d => Case.weight leaf d
  | .hole _ => 1

/-- Put parts of at most this weight behind holes. -/
partial def cut (most : Nat) (t : Cert (Case α)) : StateM (Array (Cert (Case α))) (Cert (Case α)) := do
  let behind := do
    modify (·.push t)
    pure (.hole ((← get).size - 1))
  if Cert.weight leaf t ≤ most then
    if Cert.weight leaf t ≤ 10 then pure t else behind
  else match t with
    | .move m kids => .move m <$> kids.mapM (cut most)
    | .arms kids => .arms <$> kids.mapM (cut most)
    | .any kids => .any <$> kids.mapM (cut most)
    | .cover kids => .cover <$> kids.mapM (cut most)
    | .fresh k => .fresh <$> cut most k
    | .maps k => .maps <$> cut most k
    | .range k => .range <$> cut most k
    | .guard t k => .guard t <$> cut most k
    | _ => behind

partial def Cert.asks (leaf : α → List Move) : Cert (Case α) → List Move
  | .move m kids => (if kids.length > 1 then [m] else []) ++ kids.flatMap (Cert.asks leaf)
  | .arms kids | .any kids | .cover kids => kids.flatMap (Cert.asks leaf)
  | .fresh k | .maps k | .range k => Cert.asks leaf k
  | .guard t k => Total.asks t ++ Cert.asks leaf k
  | .off | .hole _ => []
  | .done d => Case.asks leaf d

/-- Neighbours that together weigh at most this much, as ranges. -/
def bunches (most : Nat) (weights : List Nat) : List (Nat × Nat) :=
  let ranges := weights.zipIdx.foldl (init := ([] : List (Nat × Nat × Nat))) fun rs (w, i) => match rs with
    | (a, b, n) :: rest => if n + w ≤ most then (a, b + 1, n + w) :: rest else (i, i + 1, w) :: rs
    | [] => [(i, i + 1, w)]
  (ranges.map fun (a, b, _) => (a, b)).reverse

/-- The cases of the source state, which is the same term in each. -/
partial def ownCases {α} : Case α → Cert (Case α)
  | .leaf a => .done (.leaf a)
  | .move m kids => .move m (kids.map ownCases)

/-- The certificate with holes, what fills them, and what to check together: ranges of groups, each with
the ranges of its parts. Every piece checks the top again, and the top of its group. Groups as heavy as
the mean of a piece and the whole keep both small. -/
def inPieces (most : Nat) (t : Cert (Case α)) :
    Cert (Case α) × Subs (Case α) × List (Nat × Nat × List (Nat × Nat)) :=
  let all := Cert.weight leaf t
  if all ≤ most then (t, [], [(0, 0, [(0, 0)])]) else
  let (top, groups) := (cut leaf (all * most).toFloat.sqrt.toUInt64.toNat t).run #[]
  let subs : Subs (Case α) := groups.toList.map fun g =>
    if Cert.weight leaf g ≤ most then (g, []) else
      let (g, parts) := (cut leaf most g).run #[]
      (g, parts.toList)
  let longest := F0.V11.Sym.longest subs
  let ranges := (bunches most (groups.toList.map (Cert.weight leaf))).map fun (a, b) =>
    let parts := if b == a + 1 then ((subs[a]?.map (·.2)).getD []) else []
    let rs := bunches most (parts.map (Cert.weight leaf))
    (a, b, if rs.isEmpty then [(0, longest)] else
      rs.zipIdx.map fun ((p, q), i) => (p, if i + 1 == rs.length then longest else q))
  (top, subs, ranges)
end

/-! ## All of it -/

structure Options where
  observed : Domains := []
  /-- Most values listed without sizing a cell from an exact sum type. -/
  cap : Nat := 16
  /-- Same ceiling as the automatic proposer's Policy.most. An explicit cap overrides it. -/
  variantCap : Nat := 128
  /-- Most values of a range that is listed. A longer one is an integer with bounds. -/
  span : Nat := 16
  /-- The numbers of the state whose values are listed although `span` does not, one bit for each. -/
  single : Nat := 0
  /-- `span` for the numbers of an image, if it is not the same. -/
  images : Option Nat := none
  /-- The length of the longest sequence in a kept state. Without it a sequence has no skeleton. -/
  seq : Nat := 0
  limit : Nat := 4000
  guards : Nat := 24
  fresh : Nat := 8
  /-- With 1 an integer from a domain is one new cell, however few there are, unless the domain has the range of a key. -/
  drawn : Nat := 0
  /-- 1 to say on stderr what is being proved. -/
  log : Nat := 0
  /-- The weight of one piece of a proof. -/
  piece : Nat := 1000
  /-- The place of `step_properties` in the model. Without it the properties are not judged. -/
  edges : Option Nat := none
  /-- Most values of an integer cell that are taken one by one, where an operator has no rule. -/
  pin : Nat := 0
  /-- Most marks. Without them a count of unknown cells splits every one of them. -/
  marks : Nat := 0
  /-- The most cases for one clause of an invariant at the state of the hint, before it goes part by part. -/
  own : Nat := 0
  /-- With 1 the elements of a domain are followed by kind, so that no set of starts is listed. -/
  sets : Nat := 0
  /-- The place of `refines` in the model. Without it no request is judged. -/
  maps : Option Nat := none
  /-- The greatest integer in a sequence of integers, which are positive. With 0 there is no such sequence. -/
  ints : Nat := 0

/-- The first state that `init` gives within the constraints, and its path. -/
def firstStart (c : Context) (init : Nat) (sets : Bool) : IO (List Pick × V) := do
  let nil : Cube := ⟨[], []⟩
  let ok := fun (s : Sv) => .ok <| match s.known nil with
    | some v => holds (c.lets none v)
    | none => false
  let some ps ← path c.base.prog nil (← IO.mkRef []) (← IO.mkRef 10000000) ok [] budget [] (.call init []) sets
      (initial := true)
    | throw (.userError "init has no path")
  let some v := (F0.V11.Sym.follow c.base.prog nil deep [] budget [] (.call init []) ps).bind (·.known nil)
    | throw (.userError "init: the path was refused")
  pure (ps, v)

/-- Try the other end of a small initial range on the same path. This is
only a second sample for the map layout. Every start still has to land. -/
private def upperStart (p : Prog) (cap : Nat) : Nat → Follower
  | 0, _, _, _, _, _ => none
  | k + 1, s, n, env, a, ps => do
    let n + 1 := n | none
    let c : Cube := ⟨[], []⟩
    let (.any d _, .within _ :: rest) := (a, ps)
      | followAct p c (upperStart p cap k) s n env ps a
    let some (lo, hi) := rangeOf p c n env d | none
    guard (lo.ts.isEmpty && hi.ts.isEmpty && hi.k - lo.k < cap)
    followAct p c (follow p c k) s n env (.within (.val (.int hi.k)) :: rest) a

/-- Writers extending a safety proof must assign the same cells to the state.
In particular, the source invariants determine which set rows use membership bits. -/
def Options.stateSkeleton (opts : Options) (c : Context) (init : Nat) (pick : List Pick)
    (env : Env) (t : Ty) (v : V) : Except String (Sv × Skeleton) :=
  let initial : Skeleton := { single := opts.single, observed := opts.observed, byMember := memberRows c.base, variantCap := opts.variantCap }
  let other := Thunk.mk fun _ => do
    guard (pick.any (· matches .within _))
    let s ← upperStart c.base.prog opts.cap deep [] budget [] (.call init []) pick
    let w ← s.known ⟨[], []⟩
    guard (holds (c.lets none w))
    return w
  (skeleton env opts.cap opts.span opts.seq opts.ints t v "s"
    (other := fun _ => other.get)).run initial

/-- The first mark that an evaluation lacks, in the first `left` cases. A cell that a case has narrowed is no
measure of which values the mark is about. -/
partial def lacking (ev : Cube → Sx Bool) (whole : Cube) (left : Nat) (c : Cube) : Option (Nat × List V) × Nat :=
  if left == 0 then (none, 0) else
  let each := fun (cs : List Cube) => cs.foldl (init := (none, left - 1)) fun (found, n) c =>
    if found.isSome then (found, n) else lacking ev whole n c
  let size := fun (c : Cube) (i : Nat) => match nth c.doms i with
    | some (.fin vs) => vs.length
    | _ => 0
  match ev c with
  | .need (.mark i vs) => if size c i == size whole i then (some (i, vs), left) else
      each ((probeCases c i).getD [])
  | .need (.split i) => each ((probeCases c i).getD [])
  | .need (.ask a) => each [c.know a, c.know a.neg]
  | _ => (none, left - 1)

/-- The cube with the marks that these evaluations ask for. -/
partial def marking (most : Nat) (evs : List (Cube → Sx Bool)) (c : Cube) : Cube :=
  match most with
  | 0 => c
  | n + 1 => match evs.findSome? fun ev => (lacking ev c 3000 c).1 with
    | some (i, vs) => marking n evs { c with doms := c.doms ++ [.mark i vs] }
    | none => c

/-- For an unconditional `all` over a set with membership bits, test its body
on each possible member before enumerating subsets. Only specialize a test
decided on the whole cube. A guard, a fault or an unknown leaves it alone. -/
private def excludedMembers (p : Prog) (c : Cube) (env : List Sv) (e : Core) : List Nat :=
  let ev := sev p c budget env
  match e with
  | .ite a b (.lit (.bool false)) => excludedMembers p c env a ++ excludedMembers p c env b
  | .let_ a b => match ev a with
    | .ok v => excludedMembers p c (v :: env) b
    | _ => []
  | .all d b => Id.run do
    let .ok s@(.pick ..) := ev d | return []
    let some (gs, vs) := s.setOf c | return []
    let mut absent := []
    for g in gs, v in vs do
      let .ok holds := (sev p c budget (.val v :: env) b).bind (Sv.truth c) | return []
      if !holds then
        if let .cell i := g then absent := i :: absent
    return absent
  | _ => []

/-- Remove only constant set slots. Sequence prefixes and rows carry symbolic
payloads. The remaining slots keep their cell numbers and relative order. -/
private partial def omitMembers (absent : Std.HashSet Nat) : Sv → Sv
  | .con k xs => .con k (xs.map (omitMembers absent))
  | .list xs => .list (xs.map (omitMembers absent))
  | .pick gs xs =>
    if !(xs.all (· matches .val _)) then .pick gs xs else
    let pairs := (gs.zip xs).filter fun (g, _) => match g with
      | .cell i => !absent.contains i
      | _ => true
    .pick (pairs.map Prod.fst) (pairs.map Prod.snd)
  | s => s

/-- The model's functions, one more for each conjunct of the hint's invariants, and the facts among
them. A conjunct that holds in every state of the skeleton is left out. -/
def hintOf (p q : Program) (shape : Sv) (sk : Skeleton) (marks : Nat) : Hint × List String × List (Nat × Nat) := Id.run do
  let raw : Cube := ⟨sk.doms.toList, sk.facts.toList⟩
  let absent := q.invariants.flatMap fun f =>
    match nth q.prog.funcs f with
    | some e => excludedMembers q.prog raw [shape] e
    | none => []
  -- This only proposes a smaller shape. Starts and successors must still fit
  -- it, and the model's original invariants are still checked on that shape.
  let shape := if absent.isEmpty then shape else omitMembers (Std.HashSet.ofList absent) shape
  let doms := absent.foldl (fun ds i => ds.setIfInBounds i (.fin [.bool false])) sk.doms
  let truth := fun (e : Core) (c : Cube) => (sev q.prog c budget [shape] e).bind (Sv.truth c)
  let mut cube : Cube := marking marks (q.invariants.map fun f => truth (.call f [.var 0])) ⟨doms.toList, raw.facts⟩
  let mut funcs := q.prog.funcs
  let mut preds := []
  let mut labels := []
  let mut seen := []
  let mut from_ := []
  -- A function number alone does not identify a predicate across programs.
  let sameProgram := !p.invariants.isEmpty && enc p.prog == enc q.prog
  for (f, index) in q.invariants.zipIdx do
    let clauses := pieces q.prog cube shape id [shape] (.call f [.var 0])
    for (e, clause) in clauses.zipIdx do
      let text := (encCore e).compress
      if seen.contains text then continue
      seen := text :: seen
      let ev := truth e
      cube := marking (marks - (cube.doms.length - sk.doms.size)) [ev] cube
      match bounds cube ev with
      | some [] => pure ()
      | some fs => cube := { cube with facts := cube.facts ++ fs }
      | none =>
        -- pieces binds the argument of the outer call. If that is all it did,
        -- prove the source function itself at starts and landings. Its hypothesis
        -- then discharges the original assertion without crossing tables.
        if sameProgram && p.invariants.contains f && clauses.length == 1 &&
            (nth p.prog.funcs f).any (fun b => encCore (.let_ (.var 0) b) == encCore e) then
          preds := preds ++ [(Table.model, f)]
        else
          preds := preds ++ [(Table.hint, funcs.length)]
          funcs := funcs ++ [e]
        labels := labels ++ [s!"{f}: {text.take 1200}"]
        from_ := from_ ++ [(index, clause)]
  -- What the model itself asserts has to follow, so its own counts need their marks too.
  let owed := p.invariants.map fun f => fun (c : Cube) => (sev p.prog c budget [shape] (.call f [.var 0])).bind (Sv.truth c)
  cube := marking (marks - (cube.doms.length - sk.doms.size)) owed cube
  ({ shape, cube, q := { q.prog with funcs }, preds }, labels, from_)

/-- When the split clauses are hard to reassemble, keep the source declarations too.
They add obligations at starts and successors. The indices of the split clauses stay put. -/
def splitSources (p q : Program) (h : Hint) (places : List (Nat × Nat)) : List Nat :=
  if enc p.prog != enc q.prog then [] else
  ((h.preds.zip places).filterMap fun ((t, _), (i, _)) => do
    guard (t.same .hint)
    let f ← q.invariants[i]?
    guard (p.invariants.contains f)
    return f).eraseDups

def withSources (h : Hint) (labels : List String) (fs : List Nat) : Hint × List String :=
  ({ h with preds := h.preds ++ fs.map fun f => (Table.model, f) },
   labels ++ fs.map fun f => s!"{f}: whole declaration")

private partial def hasTaggedQueue : Sv → Bool
  | .pick _ xs => (taggedLayout xs).any (fun t => !t.onKey) || xs.any hasTaggedQueue
  | .con _ xs | .list xs => xs.any hasTaggedQueue
  | _ => false

def stubOf (g : Graph) (m : String) : IO Context :=
  match Loads.readCR (fun _ _ => .done [.bool false] false) g m with
  | .ok c => pure { c with base := { c.base with starts := [] } }
  | .error (.admission w) => throw (.userError s!"admission: {w}")
  | .error (.gap (.construct what span)) =>
    -- A construct span carries no file identity when there are imports.
    let site := match g.files with
      | [file] => s!"{file.path} bytes {span.lo}..{span.hi}"
      | _ => s!"bytes {span.lo}..{span.hi}"
    throw (.userError s!"the model {m} does not load: {what} at {site}")
  | .error _ => throw (.userError "the model does not load")

def Options.read (o : Options) (text : String) : Except String Options := do
  let [key, value] := text.splitOn "=" | throw text
  if key == "observed" then
    let .arr rows ← Json.parse value | throw "domains"
    let observed : Domains ← rows.toList.mapM fun row => do
      let .arr #[path, .arr vs] := row | throw "domain"
      pure (← fromJson? path, ← vs.toList.mapM V.ofJson)
    return { o with observed }
  let some n := value.toNat? | throw text
  match key with
  | "cap" => pure { o with cap := n, variantCap := n }
  | "span" => pure { o with span := n }
  | "single" => pure { o with single := n }
  | "seq" => pure { o with seq := n }
  | "limit" => pure { o with limit := n }
  | "guards" => pure { o with guards := n }
  | "fresh" => pure { o with fresh := n }
  | "drawn" => pure { o with drawn := n }
  | "log" => pure { o with log := n }
  | "piece" => pure { o with piece := n }
  | "edges" => pure { o with edges := some n }
  | "maps" => pure { o with maps := some n }
  | "images" => pure { o with images := some n }
  | "pin" => pure { o with pin := n }
  | "marks" => pure { o with marks := n }
  | "ints" => pure { o with ints := n }
  | "sets" => pure { o with sets := n }
  | "own" => pure { o with own := n }
  | _ => throw text

/-! ## Diagnostics

What is said of a certificate that could not be made. A counterexample to induction is a state that the
hint's invariant allows and a step from it that leaves the invariant. Nobody has shown that the state is
reachable, so it says that the invariant is too weak and nothing about the model. Only a trace from a start
that is replayed refutes a model, and nothing here makes one. -/

/-- The cells that a state shows. A place past the end of a sequence is not shown. -/
partial def showing (c : Cube) : Sv → List Nat
  | .cell i => [i]
  | .lin _ ts => ts.map (·.2)
  | .con _ ss | .list ss => ss.flatMap (showing c)
  | .pick hs ss => (hs.zip ss).flatMap fun (h, s) =>
    let gone := match h with
      | .lit b => !b
      | .cell i => match c.value i with | some (.bool b) => !b | _ => false
      | .any _ => false
    if gone then [] else showing c s
  | _ => []

/-- Assignments of the cells that satisfy the cube and every hypothesis, a few of them. -/
partial def assignments (left : IO.Ref Nat) (x : Ctx) (visit : (Nat → V) → Make Bool) : Make Bool := do
  if (← left.get) == 0 then return true
  left.modify (· - 1)
  let T := (← job).T
  -- A matching Boolean holds throughout this cube. Carry only undecided
  -- hypotheses into its children, in order, even if they suggest no move.
  let mut pending := []
  let mut want := none
  for h in x.hyps do
    match verdict T x.cube h with
    | .fault => return false
    | .ok b => if b != h.value then return false
    | .need w =>
      pending := h :: pending
      if want.isNone then want := moveOf w
  if (contradiction x.cube).isSome then return false
  let x := { x with hyps := pending.reverse }
  let next := fun (m : Move) => do
    for y in m.cases T x do if ← assignments left y visit then return true
    return false
  if let some m := want then return ← next m
  -- The hypotheses hold. What is still open are cells that they do not read.
  let open_ := x.cube.doms.zipIdx.find? fun (d, _) => match d with | .fin [_] | .mark .. => false | _ => true
  match open_ with
  | none =>
    let value := fun i => (x.cube.value i).getD (.bool false)
    if x.cube.facts.all fun f => decide (f.eval value ≤ 0) then visit value else return false
  | some (.fin (v :: _), i) =>
    -- The other values of a cell that the state does not show give the same state.
    if (showing x.cube (← job).h.shape).contains i || x.cube.facts.any (·.ts.any (·.2 == i)) then next (.split i)
    else assignments left { x with cube := x.cube.fix i v } visit
  | some (_, i) =>
    -- A few integers: near zero, and near the constants of the facts about the cell.
    let near := x.cube.facts.flatMap fun f => if f.ts.any (·.2 == i) then [f.k, -f.k, f.k + 1, 1 - f.k] else []
    for z in ([0, 1, 2, -1, 3] ++ near).eraseDups do
      if ← assignments left { x with cube := x.cube.fix i (.int z) } visit then return true
    return false

/-- The first predicate of the hint that is not true of the state, or `none` in front of that if the state
has another shape. -/
def breaks (j : Job) (v : V) : Option (Option Nat) :=
  let nil : Cube := ⟨[], []⟩
  let seated := match fitting nil j.h.shape (.val v) (Array.replicate j.h.cube.doms.length none) with
    | .ok σ =>
      let cells := (seating nil j.h.cube.doms σ).map (·.getD (.val (.bool false)))
      nil.seats cells j.h.cube && nil.fits cells j.h.shape (.val v)
    | _ => false
  if !seated then some none else
  (j.h.preds.findIdx? fun (tb, f) => match eval (j.T tb) budget [] (.call f [.lit v]) with
    | .ok (.bool true) => false
    | _ => true).map some

/-- What goes wrong at this state in one step, computed by the canonical evaluator. -/
def witness (j : Job) (v : V) : Option (String × Option Nat × Option V) :=
  if (breaks j v).isSome || !holds (j.c.lets none v) then none else
  match j.c.base.look v with
  | .fault | .gap _ => some ("the step faults or has no result", none, none)
  | .ok (_, some _) => some ("the state itself fails a check of the model", none, none)
  | .ok (ws, none) => if let some (r, _) := j.request then
      if !(match r.look v with | .ok _ => true | _ => false) then some ("the map or the spec has no result", none, none) else
      if j.phase == "seen" then none else ws.findSome? fun w => match r.moves ⟨v, w⟩ with
        | .ok true => none
        | .ok false => some ("a step that is none of the spec", none, some w)
        | _ => some ("the map or the spec has no result after a step", none, some w)
    else if j.phase == "edges" then ws.findSome? fun w => do
      let e ← j.judged
      let of_ := fun (slot : Nat) => (e.setting.names[slot]?).getD "?"
      match (StepContext.mk j.c e.table (some e.setting) e.properties).judge ⟨v, w⟩ with
      | .ok (some (.stepPropertyFalse i)) => some (s!"a step on which {of_ i} is false", none, some w)
      | .ok (some (.stepPropertyFault i)) => some (s!"a step on which {of_ i} faults", none, some w)
      | _ => none
    else ws.findSome? fun w => match j.c.lets (some v) w with
    | .ok true => (breaks j w).map fun p => ("the successor leaves the invariant", p, some w)
    | .ok false => if j.c.base.sound w then none else some ("an excluded successor fails a check of the model", none, some w)
    | _ => some ("a constraint has no result", none, some w)

/-- The branch, with a counterexample to induction if a short search finds one. -/
def report (j : Job) (places : List (Nat × Nat)) (branch : Json) (x : Ctx) : IO Json := do
  let from_ := fun (p : Option Nat) => match p.bind (places[·]?) with
    | some (inv, clause) => Json.mkObj [("invariant", inv), ("clause", clause)]
    | none => .null
  let found ← IO.mkRef none
  if !["start", "table", "image", "opened"].contains j.phase then
    let _ ← (assignments (← IO.mkRef 20000) x fun value => do
      let v := j.h.shape.inst value
      -- An induction input need not be reachable. A recursive action can
      -- loop on it while we are explaining an already failed obligation.
      -- End the optional search when a transition exhausts the probe.
      -- Only the ordinary witness check can supply an example.
      let p := j.c.base
      let .done .. := F0.V11.run p.prog deep [v] (.call p.next [.var 0]) | return true
      match witness j v with
      | some (why, p, w) => found.set (some (value, v, why, p, w)); return true
      | none => return false).run j
  let cti := match ← found.get with
    | none => Json.null
    | some (value, v, why, p, w) => Json.mkObj [("why", why), ("breaks", from_ p), ("state", enc v),
        ("values", enc ((List.range j.h.cube.doms.length).map fun i => Sv.val (value i))),
        ("successor", (w.map enc).getD .null),
        ("cells", .mkObj (j.names.toList.zipIdx.map fun (n, i) => (n, enc (value i))))]
  let place := match branch.getObjVal? "predicate" with
    | .ok (.num ⟨z, 0⟩) => some z.toNat
    | _ => none
  pure (branch.mergeObj (.mkObj [("lost", from_ place), ("cti", cti), ("refutes_model", false)]))

def finiteRequests (g : Graph) (model : String) (opts : Options) : IO (List Refined) :=
  match opts.maps, placedOf g model with
  | none, _ => pure []
  | some n, .ok (ss, rs) => do
    if let some (k, _) := ss.find? fun s => decide (s.2 ≠ .selected) then
      throw (.userError s!"request {k.position}.{k.index} is not one that the finite route judges")
    if rs.isEmpty || rs.any (·.at_.position != n) then
      throw (.userError s!"entry {n} of the model has no request that is judged")
    pure rs
  | some _, .error e => throw (.userError e)

/-- Locate the action selected by the original model, before names are rewritten. A spec
reference locates the selection in the entry file, even when its actions live elsewhere. -/
private def actionSite (g : Graph) (model key : String) : Option String := do
  let file ← g.files.find? (·.path == g.entry)
  let models := file.ast.items.filterMap fun | .model m => some m | _ => none
  let selected ← models.find? (·.name.text == model)
  let entries ← (F0.Modules.inherited models selected models.length).toOption
  if let some (.mk (.path p) _, span) := SourceSem.setting entries key then
    let name := String.intercalate "::" (p.segments.map (·.text))
    return s!"{key} = {name} at {file.path} byte {span.lo}"
  let .spec p span ← entries.find? (· matches .spec ..) | none
  let name := String.intercalate "::" (p.segments.map (·.text))
  return s!"{key} from spec {name} at {file.path} byte {span.lo}"

/-- An invariant can be folded into membership bits or bounds. When fitting
fails before the predicate checks, ask the original model about the concrete
successor, independently of the hint's predicate numbers. The example need
not follow the branch that stopped the writer. -/
private def exampleFailure (p : Program) (report : Json) : Option String := do
  let cti ← (report.getObjVal? "cti").toOption
  let value ← (cti.getObjVal? "successor").toOption
  guard (value != .null)
  let w ← (V.ofJson value).toOption
  let i ← p.invariants.findIdx? fun f => eval p.prog budget [] (.call f [.lit w]) matches .ok (.bool false)
  return s!", induction example (reachability unknown) has a successor where model invariants[{i}] is false"

/-- Only annotate the exception that corresponds to this branch. A lost predicate has
its own location in the hint and the report remains the input to the proposer. -/
private def actionFailure (g : Graph) (model : String) (p : Program) (branch : Json) (e : IO.Error) : Option String := do
  let .userError msg := e | none
  let phase ← (branch.getObjValAs? String "phase").toOption
  let what ← (branch.getObjValAs? String "obligation").toOption
  guard (msg.startsWith (what ++ "\n") && (branch.getObjVal? "predicate").toOption == some .null)
  let (label, key) ← match phase with
    | "start" => some ("start", "init")
    | "step" => some ("step", "next")
    | "own" => if what == "a deadlock" then some ("successor", "next") else none
    | _ => none
  let site ← actionSite g model key
  let detail := if phase == "step" then (exampleFailure p branch).getD "" else ""
  return s!"{what} in the {label} obligation, {site}{detail}{msg.drop what.length}"

private def writeAttempt (strengthen : Skeleton → Skeleton)
    (extra : Graph → String → Nat → Job → IO (List (String × Json)))
    (g : Graph) (model : String) (c q : Context) (out : String) (opts : Options)
    (requestsOf : Graph → String → Options → IO (List Refined)) (adjust : Hint → Hint)
    (retry : Option (IO.Ref Bool)) : IO UInt32 := do
  let some init := Loads.initOf g model | throw (.userError "no init")
  let begin_ ← IO.monoMsNow
  let (pick, v) ← firstStart c init (opts.sets > 0)
  let (env, t) ← IO.ofExcept (stateType g model)
  let (shape, sk) ← match opts.stateSkeleton c init pick env t v with
    | .ok r => pure r
    | .error e => throw (.userError ((fieldFailure g env t e).getD e))
  let (h, labels, places) := hintOf c.base q.base shape (strengthen sk) opts.marks
  let h := adjust h
  let sources := fun () => splitSources c.base q.base h places
  -- Reassembling a quantifier over a tagged sequence can require sorting
  -- every permutation of its symbolic payloads. Try the existing whole
  -- declarations first there, with the split-only proof as the fallback.
  let preferred := if hasTaggedQueue shape then sources () else []
  let wholeFirst := !preferred.isEmpty
  if wholeFirst then
    if let some again := retry then again.set true
  let (h, labels) := match retry, wholeFirst with
    | some _, true => withSources h labels preferred
    | none, false => withSources h labels (sources ())
    | _, _ => (h, labels)
  let missing : Nat → IO Unit := fun f => do
    if let some again := retry then
      if (sources ()).contains f then again.set true
  let judged ← match opts.edges, judgedOf g model with
    | none, _ => pure none
    | some n, .ok e => if e.setting.position == n then pure (some e) else
        throw (.userError s!"step_properties is entry {e.setting.position} of the model")
    | some _, .error e => throw (.userError e)
  let h := match judged with
    | some e => { h with steps := e.table.prog }
    | none => h
  let failed ← IO.mkRef none
  let start_ := fun (phase : String) => do
    pure { c, h, names := sk.names, labels := labels.toArray, frames := ← IO.mkRef #[]
           known := ← IO.mkRef (Array.replicate h.preds.length none), limit := opts.limit
           guards := opts.guards, fresh := opts.fresh, drawn := opts.drawn > 0, named := sk.fixed.toList, log := opts.log > 0, piece := opts.piece
           judged, pin := opts.pin, phase, failed, sets := opts.sets > 0, own := opts.own, divided := ← IO.mkRef none : Job }
  if opts.log > 0 then for (l, i) in labels.zipIdx do (← IO.getStderr).putStrLn s!"label {i} {l}"
  -- A killed process cannot write a failure report. Flush each announcement before the
  -- work it describes. The model itself is the location for obligations with no single action.
  let site : Option (String → String) := do
    let file ← g.files.find? (·.path == g.entry)
    let models := file.ast.items.filterMap fun | .model m => some m | _ => none
    let selected ← models.find? (·.name.text == model)
    let es := (F0.Modules.inherited models selected models.length).toOption.getD []
    return fun phase =>
      let (label, key) := match phase with
        | "start" => ("start", "init")
        | "step" => ("step", "next")
        | "own" => ("state checks", "")
        | "edges" => ("step properties", "step_properties")
        | "table" => ("step property initialization", "step_properties")
        | _ => (s!"refinement ({phase})", "")
      let span := ((SourceSem.setting es key).map (·.2)).getD selected.span
      s!"{label} for {model} at {file.path} byte {span.lo}"
  let announce := fun (phase : String) => do
    if let some where_ := site then
      let stdout ← IO.getStdout
      stdout.putStrLn s!"obligation\t{where_ phase}"
      stdout.flush
  let guarded := fun {α : Type} (j : Job) (m : Make α) => (try announce j.phase *> m.run j catch e => do
    if let some again := retry then
      if ← again.get then throw e
    if let some (branch, x) ← failed.get then
      if opts.log > 0 then (← IO.getStderr).putStrLn s!"failed {branch.pretty}"
      let failure ← report j places branch x
      IO.FS.writeFile (out ++ ".failure") (failure.pretty ++ "\n")
      if let some msg := actionFailure g model j.c.base failure e then throw (.userError msg)
    throw e : IO α)
  -- The requests, each with a pattern for its images. The sample is the image of the first start.
  let placed ← requestsOf g model opts
  let images ← placed.mapM fun r => do
    let .ok a := r.imageOf v | throw (.userError "the first start has no image")
    let (shape, sk) ← match do
        let (env, _) ← stateType g model
        (skeleton env opts.cap (opts.images.getD opts.span) opts.seq opts.ints (.data r.image) a "image").run {} with
      | .ok r => pure r
      | .error e => throw (.userError e)
    -- The spec has to answer from every state of the pattern, so a number of an image has room for its sums.
    let room := sk.doms.toList.zipIdx.flatMap fun (d, i) => match d with
      | .int => [(⟨-imageRoom, [(-1, i)]⟩ : Atom), ⟨-imageRoom, [(1, i)]⟩]
      | _ => []
    let cube : Cube := ⟨sk.doms.toList, sk.facts.toList ++ room⟩
    let spec := { (← start_ "image") with
      c := ⟨{ c.base with prog := r.table }, []⟩, h := { shape, cube, q := r.table, preds := [] }, names := sk.names }
    let next ← guarded spec (acting running ⟨cube, []⟩ [] budget [shape] (.call r.next [.var 0]))
    let init ← guarded spec (acting running nothing [] budget [] (.call r.init []))
    let (next, nextSubs, nextParts) := inPieces (fun _ => 3) opts.piece next
    let (init, initSubs, initParts) := inPieces (fun _ => 3) opts.piece init
    pure ((r, (⟨shape, cube, next, nextSubs, init, initSubs⟩ : Image)), [nextParts, initParts])
  let requests := images.map (·.1)
  let imageParts := images.map (·.2)
  let first ← start_ "start"
  let start ← guarded first (acting entering nothing [] budget [] (.call init []))
  IO.println s!"start\t{(← IO.monoMsNow) - begin_}"
  -- Everything about an arbitrary state of the invariant, with the cells that `h` has for quotients.
  let steps := fun (h : Hint) (divided : IO.Ref (Option (Int × Atom))) => do
    let second := { (← start_ "step") with h, divided }
    let x := source c h
    if let some m ← (dead x).run second then
      throw (.userError s!"the invariant holds nowhere: {(enc m).compress}")
    let checks := SourceChecks.mk x.hyps.length (x.hyps.map (sourceTest second.T x.cube)) (← IO.mkRef {})
    let run ← match tabulatedStep c h x with
      | some t => pure t
      | none =>
        guarded { second with checks := some checks }
          (acting (if c.steps.isEmpty then entering else crossing) x [] (stepFuel c) [h.shape] (stepAct c))
    IO.println s!"step\t{(← IO.monoMsNow) - begin_}"
    let own ← guarded { second with phase := "own", checks := some checks, missing } (owning x (some run))
    let judging_ ← match judged with
      | none => pure none
      | some _ => do
        let run ← guarded { second with phase := "edges" }
          (acting judging x [] (budget + 1) [h.shape] (paired c.base.next))
        IO.println s!"edges\t{(← IO.monoMsNow) - begin_}"
        let asks : Keep → List Move := fun
          | .same => []
          | .all ts => ts.flatMap Total.asks
        IO.println s!"asked\tedges\t{tally h.cube (Cert.asks asks run)}"
        pure (some run)
    let maps ← requests.mapM fun (r, p) => do
      let on := fun (phase : String) => { second with phase, request := some (r, p) }
      let seen ← guarded (on "seen") (acting seeing x [] budget [h.shape] (.ret (.var 0)))
      let opened ← guarded (on "opened") (acting opening nothing [] budget [] (.call init []))
      let moved ← guarded (on "moved") (acting moving x [] (budget + 1) [h.shape] (paired c.base.next))
      IO.println s!"map\t{(← IO.monoMsNow) - begin_}"
      let asks := Cert.asks (fun (t : Seen) => Two.asks t.two) seen ++
        Cert.asks (fun (t : Moved) => Two.asks t.two ++ Case.asks (fun _ => []) t.how) moved
      IO.println s!"asked\tmap\t{tally h.cube asks}"
      let (seen, seenSubs, seenParts) := inPieces seeing.weight opts.piece seen
      let (opened, openedSubs, openedParts) := inPieces opening.weight opts.piece opened
      let (moved, movedSubs, movedParts) := inPieces moving.weight opts.piece moved
      pure ((⟨p, seen, seenSubs, opened, openedSubs, moved, movedSubs⟩ : MapCert), [seenParts, openedParts, movedParts])
    pure (second, run, own, judging_, maps)
  -- A quotient is known to be needed only once something asks for it. Then all is looked for again with a cell for it.
  let mut h := h
  let mut result := none
  while result.isNone do
    let divided ← IO.mkRef none
    try result := some (← steps h divided)
    catch e =>
      let some q ← divided.get | throw e
      h := { h with quots := h.quots ++ [q] }
  let some (second, run, own, edged, maps) := result | throw (.userError "no step")
  let more : List (String × Json) ← match judged, edged with
    | some e, some run => do
      -- The table of the properties has an `init` of its own, which must run through as well.
      let (pick, _) ← firstStart e.states e.place (opts.sets > 0)
      let third := { (← start_ "table") with c := e.states, h := anything }
      let table ← guarded third (acting entering nothing [] budget [] (.call e.place []))
      let (table, tableSubs, tableParts) := inPieces Land.weight opts.piece table
      let (run, subs, edgeParts) := inPieces Keep.weight opts.piece run
      pure [("setting", .mkObj [("position", e.setting.position), ("names", .arr (e.setting.names.map Json.str).toArray)]),
        ("tablePick", enc pick), ("table", enc table), ("tableSubs", enc tableSubs), ("tableParts", enc tableParts),
        ("edges", enc (⟨run, subs⟩ : EdgeCert)), ("edgeParts", enc edgeParts)]
    | _, _ => pure []
  let mapped := maps.zipIdx.map fun ((t, _), i) => (s!"map{i}", enc t)
  let mapParts := (imageParts.zip maps).map fun (first, _, rest) => first ++ rest
  let frames ← second.frames.get
  let ownAsks : Own → List Move := fun
    | .range t => Case.asks (fun _ => []) t
    | .live t => Case.asks Live.asks t
    | .inv w => Why.asks w
  let said := fun (phase : String) (ms : List Move) => IO.println s!"asked\t{phase}\t{tally h.cube ms}"
  said "start" (Cert.asks Land.asks start)
  said "step" (Cert.asks Land.asks run ++ (← second.frames.get).toList.flatMap fun r => Case.asks (fun _ => []) r.tree)
  said "own" (own.flatMap (Case.asks ownAsks))
  let (run, subs, stepParts) := inPieces Land.weight opts.piece run
  let (own, ownSubs, ownParts) := inPieces Own.weight opts.piece (.arms (own.map ownCases))
  let (start, startSubs, startParts) := inPieces Land.weight opts.piece start
  let step : StepCert := ⟨frames.toList, run, subs, own, ownSubs⟩
  IO.println s!"cells\t{h.cube.doms.length}\tfacts\t{h.cube.facts.length}\tpredicates\t{h.preds.length}"
  IO.println s!"proved\t{(← IO.monoMsNow) - begin_}"
  let framed := fun (rs : List Frame) => bunches opts.piece (rs.map fun r => Case.weight (fun _ => 3) r.tree)
  let startFrames := (← first.frames.get).toList
  let parts : List (String × Json) := [("model", model), ("hint", enc h), ("startFrames", enc startFrames),
    ("startFrameParts", enc (framed startFrames)), ("frameParts", enc (framed frames.toList)),
    ("start", enc start), ("startSubs", enc startSubs), ("startParts", enc startParts), ("pick", enc pick),
    ("step", enc step), ("stepParts", enc stepParts), ("ownParts", enc ownParts),
    ("mapParts", enc mapParts), ("requests", enc (placed.map fun r => (r.at_.position, r.at_.index)))]
  let additional ← extra g model init second
  let j := Json.mkObj (parts ++ more ++ mapped ++ additional)
  IO.FS.writeFile out (j.compress ++ "\n")
  return 0

/-- A second obligation can strengthen the proposed skeleton and use exactly the
same final invariant as the safety certificate, including any added quotients. -/
def writeFor (strengthen : Skeleton → Skeleton)
    (extra : Graph → String → Nat → Job → IO (List (String × Json)))
    (g : Graph) (model : String) (c q : Context) (out : String) (opts : Options)
    (requestsOf : Graph → String → Options → IO (List Refined)) (adjust : Hint → Hint) : IO UInt32 := do
  let attempt := writeAttempt strengthen extra g model c q out opts requestsOf adjust
  let retry ← IO.mkRef false
  try attempt (some retry)
  catch e =>
    unless ← retry.get do throw e
    -- Start afresh. No proof or frame from the first invariant carries over.
    attempt none

def writeWith (strengthen : Skeleton → Skeleton)
    (extra : Graph → String → Nat → Job → IO (List (String × Json))) (args : List String)
    (requestsOf : Graph → String → Options → IO (List Refined) := finiteRequests)
    (adjust : Hint → Hint := id) : IO UInt32 := do
  let graph :: model :: hintGraph :: hintModel :: out :: rest := args
    | throw (.userError "usage: graph model hintGraph hintModel out [option=number ...]")
  let opts ← match rest.foldlM Options.read {} with
    | .ok o => pure o
    | .error e => throw (.userError s!"option {e}")
  let g ← graphFile graph
  let c ← stubOf g model
  let q ← stubOf (← graphFile hintGraph) hintModel
  writeFor strengthen extra g model c q out opts requestsOf adjust

/-- Both CLI writers must apply the same transformation to the same predicates. -/
def declaredArgs : List String → (Hint → Hint) × List String
  | "declared" :: rest => (declaredFacts, rest)
  | args => (id, args)

/-- `<graph> <model> <hint graph> <hint model> <out> [option=number ...]` writes the certificate. -/
def main (args : List String) : IO UInt32 :=
  let (adjust, args) := declaredArgs args
  writeWith id (fun _ _ _ _ => pure []) args finiteRequests adjust

end F0.V11.Sym.Make
