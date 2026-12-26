import V11Constrain

/-!
# Symmetry over one finite atom type

`symmetry = [T]` says that renaming the atoms of `T` changes no answer (RFD0007). Here that is a
statement about the unreduced program, not a licence to look at fewer states: `Symmetric` says that
every renaming is an automorphism of the reachable graph, and `Few` that the graph has at most
`stateCap` concrete states. Safety and violations are still those of `V11Constrain`.

A value does not say which of its parts are atoms: `con 0 []` is the first atom, `None` and the first
plain constructor. A `Shape`, read from the source, says where the atoms are.

This file is a part of the statement. What checks a certificate is in `V11OrbitCert`, and nothing
here may import it.
-/

namespace F0.V11
open Surface SourceSem Frontend Loading
open F0.Canonical (Coverage)

/-! ## Renaming a value -/

/-- Where a value holds atoms of the symmetric type. `plain` holds none. The rows of `con` are the
arguments of each constructor. -/
inductive Shape where
  | plain
  | atom
  | con (rows : List (List Shape))
  | seq (s : Shape)
  | set (s : Shape)
  | map (k v : Shape)

/-- Rename the key and the value of a table entry. -/
def entryWith (f g : V → V) : V → V
  | .con t [a, b] => .con t [f a, g b]
  | p => p

mutual
/-- Rename the atoms by `f`. Sets and tables are sorted again, as `symmetry.rs` does. -/
def Shape.ren (f : Nat → Nat) : Shape → V → V
  | .plain, v => v
  | .atom, .con i vs => .con (f i) vs
  | .con rows, .con i vs => .con i (renRow f rows i vs)
  | .seq s, .list xs => .list (xs.map (Shape.ren f s))
  | .set s, .list xs => .list (toSet (xs.map (Shape.ren f s)))
  | .map k v, .list ps => .list (toSet (ps.map (entryWith (Shape.ren f k) (Shape.ren f v))))
  | _, v => v
def renRow (f : Nat → Nat) : List (List Shape) → Nat → List V → List V
  | [], _, vs => vs
  | r :: rs, i, vs => match i with | 0 => renArgs f r vs | j + 1 => renRow f rs j vs
def renArgs (f : Nat → Nat) : List Shape → List V → List V
  | s :: ss, v :: vs => Shape.ren f s v :: renArgs f ss vs
  | _, vs => vs
end

def entryFits (f g : V → Bool) : V → Bool
  | .con 0 [a, b] => f a && g b
  | _ => false

mutual
/-- The value has this shape: its atoms are among the first `n`, its sets are ascending, and so are the
keys of its tables. -/
def Shape.fits (n : Nat) : Shape → V → Bool
  | .plain, _ => true
  | .atom, .con i [] => Nat.ble (i + 1) n
  | .con rows, .con i vs => fitsRow n rows i vs
  | .seq s, .list xs => xs.all (Shape.fits n s)
  | .set s, .list xs => rising xs && xs.all (Shape.fits n s)
  | .map k v, .list ps => rising (keysOf ps) && ps.all (entryFits (Shape.fits n k) (Shape.fits n v))
  | _, _ => false
def fitsRow (n : Nat) : List (List Shape) → Nat → List V → Bool
  | [], _, _ => false
  | r :: rs, i, vs => match i with | 0 => fitsArgs n r vs | j + 1 => fitsRow n rs j vs
def fitsArgs (n : Nat) : List Shape → List V → Bool
  | [], [] => true
  | s :: ss, v :: vs => Shape.fits n s v && fitsArgs n ss vs
  | _, _ => false
end

/-! ## Permutations -/

/-- A permutation is the list of the images of `0, 1, …`. It is one of `n` atoms if it is a
rearrangement of `List.range n`. -/
def act (σ : List Nat) (i : Nat) : Nat := (nth σ i).getD i

/-- `x` at every place in a list. -/
def placeO (x : Nat) : List Nat → List (List Nat)
  | [] => [[x]]
  | y :: ys => (x :: y :: ys) :: (placeO x ys).map (y :: ·)

def arrangements : List Nat → List (List Nat)
  | [] => [[]]
  | x :: xs => (arrangements xs).flatMap (placeO x)

/-- Every permutation of `n` atoms. -/
def perms (n : Nat) : List (List Nat) := arrangements (List.range n)

/-- No permutation of `n` atoms changes the value. -/
def fixed (n : Nat) (s : Shape) (v : V) : Bool :=
  s.fits n v && (perms n).all fun σ => (s.ren (act σ) v).same v

/-! ## Reading the setting -/

/-- The setting as the source has it: its position in the model, and the one type it lists. -/
structure Grouping where
  position : Nat
  type : String
  deriving DecidableEq

def isSymmetry : ModelEntry → Bool := sets ["symmetry"]

/-- The plan lists `symmetry` among the omissions of the state semantics, and that is where this reads
it. Several types at once are refused. -/
def grouping (p : Plan) : Except String Grouping :=
  match p.view.metadata.excluded.filter (isSymmetry ·.1) with
  | [] => throw "no symmetry"
  | [(.set _ (.mk (.seq []) _) _, _)] => throw "empty symmetry"
  | [(.set _ (.mk (.seq [x]) _) _, i)] => match SourceSem.bare x with
    | some t => pure ⟨i, t.text⟩
    | none => throw "symmetry type"
  | [(.set _ (.mk (.seq _) _) _, _)] => throw "several symmetric types"
  | _ => throw "symmetry setting"

/-- Does the model ask for a temporal property? As in `Needs::refused_by`, symmetry then refuses the
model. This also refuses a property that is a safety property, and a type with one atom. -/
def asksLiveness (p : Plan) : Bool :=
  p.view.metadata.excluded.any fun
    | (.set _ (.mk (.seq []) _) _, _) => false
    | (e, _) => sets ["properties"] e

/-- Can a value of this type hold an atom of declaration `d`? -/
def holdsAtom (env : Env) (d : Nat) : Nat → List Nat → Ty → M Bool
  | 0, _, _ => .error .fuel
  | n + 1, seen, t => match t with
    | .data i => if Nat.beq i d then pure true else if seen.contains i then pure false else do
      (← signature env i).anyM fun row => row.anyM fun (_, t) => holdsAtom env d n (i :: seen) t
    | .opt t | .set t | .seq t => holdsAtom env d n seen t
    | .map k v | .res k v => do
      if ← holdsAtom env d n seen k then pure true else holdsAtom env d n seen v
    | .tuple ts => ts.anyM (holdsAtom env d n seen)
    | _ => pure false

/-- Where a value of this type holds atoms of declaration `d`. A part that can hold none is `plain`. A
type that holds atoms and itself has no finite shape. -/
def shapeOf (env : Env) (d : Nat) : Nat → List Nat → Ty → M Shape
  | 0, _, _ => .error .fuel
  | n + 1, seen, t => do
    if !(← holdsAtom env d typeDepth [] t) then return .plain
    let go := shapeOf env d n
    match t with
    | .data i =>
      if Nat.beq i d then return .atom
      if seen.contains i then throw (.frame "recursive symmetric type")
      return .con (← (← signature env i).mapM fun row => row.mapM fun (_, t) => go (i :: seen) t)
    | .opt t => return .con [[], [← go seen t]]
    | .res t e => return .con [[← go seen t], [← go seen e]]
    | .tuple ts => return .con [← ts.mapM (go seen)]
    | .set t => return .set (← go seen t)
    | .seq t => return .seq (← go seen t)
    | .map k v => return .map (← go seen k) (← go seen v)
    | _ => return .plain

/-- The most atoms the symmetric type may have here: 720 renamings. The engine tries up to `9!`. -/
def maxAtoms : Nat := 6

/-- The setting, how many atoms the type has, and the shape of the state. As in the engine, each
constant must be the same under every renaming. -/
def symmetryOf (plan : Plan) (m : String) (c : Context) : Except String (Grouping × Nat × Shape) := do
  let s ← grouping plan
  if asksLiveness plan then throw "liveness under symmetry"
  unless c.constraints.isEmpty do throw "constraints under symmetry"
  let .ok (_, all) := entryItems plan.view.graph | throw "unit"
  let items := all.filter (!isTest ·)
  let .ok model := selectModel m items | throw "selection"
  let es := entriesOf model
  let .ok (_, env) := environment items es | throw "environment"
  let some d := declAt env s.type | throw "symmetry type"
  let .ok (.atoms ls) := decl env d | throw "symmetry type"
  unless Nat.ble ls.length maxAtoms do throw "too many renamings"
  let some (e, _) := setting es "init" | throw "init"
  let some (o, _) := pair e | throw "init"
  let some i := declAt env o.text | throw "state type"
  let .ok shape := shapeOf env d depth [] (.data i) | throw "state shape"
  let even := fun (t : Ty) (v : V) => match shapeOf env d depth [] t with
    | .ok k => fixed ls.length k v
    | .error _ => false
  match env.consts.find? fun (_, t, v) => !even t v with
  | some (x, _) => throw ("a renaming changes the constant " ++ x)
  | none => return (s, ls.length, shape)

structure OrbitContext where
  /-- What `readC` gives. It alone decides the states, the steps and every failure. -/
  context : Context
  symmetry : Grouping
  /-- How many atoms the symmetric type has. -/
  size : Nat
  /-- Where a state holds them. -/
  shape : Shape

/-- The entry point for a model with `symmetry`. -/
def readO (g : Graph) (m : String) : Except Refusal OrbitContext :=
  match readC g m with
  | .error e => .error e
  | .ok c => match prepare g m with
    | .error e => .error (.admission e)
    | .ok (p, _) => match symmetryOf p m c with
      | .error e => .error (.admission e)
      | .ok (s, n, shape) => .ok ⟨c, s, n, shape⟩

/-! ## What symmetry means -/

/-- Every renaming of the `n` atoms maps the reachable graph onto itself: starts, raw steps and the
failure of each state. A deadlock is such a failure. -/
structure Symmetric (p : Program) (n : Nat) (s : Shape) : Prop where
  fits : ∀ v, Reached p v → s.fits n v = true
  starts : ∀ σ, σ.Perm (List.range n) → ∀ v ∈ p.starts, s.ren (act σ) v ∈ p.starts
  reached : ∀ σ, σ.Perm (List.range n) → ∀ v, Reached p v → Reached p (s.ren (act σ) v)
  steps : ∀ σ, σ.Perm (List.range n) → ∀ v, Reached p v →
    ∀ w, w ∈ p.edges (s.ren (act σ) v) ↔ ∃ u ∈ p.edges v, s.ren (act σ) u = w
  failure : ∀ σ, σ.Perm (List.range n) → ∀ v, Reached p v →
    p.diagnostic (s.ren (act σ) v) = p.diagnostic v

/-- The most concrete states a finite closure may have. An orbit counts with all its states. -/
def stateCap : Nat := 2000

/-- The unreduced graph has at most `count` reachable states, within the cap. -/
def Few (p : Program) (count : Nat) : Prop :=
  count ≤ stateCap ∧ ∃ vs : List V, vs.length = count ∧ ∀ v, Reached p v → v ∈ vs

/-- Safe on the unreduced graph, which is symmetric and has few states. -/
structure OrbitContext.Safe (o : OrbitContext) (count : Nat) : Prop where
  safe : o.context.Safe
  symmetric : Symmetric o.context.base o.size o.shape
  few : Few o.context.base count

/-- A trace of the unreduced graph, last state first. Every renaming of it fails in the same way. -/
structure OrbitContext.Violation (o : OrbitContext) (tr : List V) (f : Failure) : Prop where
  violation : o.context.Violation tr f
  renamed : ∀ σ, σ.Perm (List.range o.size) →
    o.context.base.Violation (tr.map (o.shape.ren (act σ))) f

def BoundO (g : Graph) (m : String) (scope : Coverage) (o : OrbitContext) : Prop :=
  readO g m = .ok o ∧ o.context.base.scope = scope

/-- `SafeC`, with a symmetry that holds and at most `count` states. The scope is that of `SafeC`, so it
still lists the setting. `OrbitStatementV11` says what a claim covers. -/
def SafeO (g : Graph) (m : String) (scope : Coverage) (count : Nat) : Prop :=
  ∃ o, BoundO g m scope o ∧ o.Safe count

def ViolationO (g : Graph) (m : String) (scope : Coverage) (tr : List V) (f : Failure) : Prop :=
  ∃ o, BoundO g m scope o ∧ o.Violation tr f

/-! ## The state semantics is that of `readC` -/

theorem readO_context {g m o} (h : readO g m = .ok o) : readC g m = .ok o.context := by
  unfold readO at h
  repeat' first | contradiction | (cases h; assumption) | split at h

theorem boundC_of_boundO {g m scope o} (h : BoundO g m scope o) : BoundC g m scope o.context :=
  ⟨readO_context h.1, h.2⟩

theorem safeC_of_safeO {g m scope n} : SafeO g m scope n → SafeC g m scope
  | ⟨o, b, s⟩ => ⟨o.context, boundC_of_boundO b, s.safe⟩

theorem violationC_of_violationO {g m scope tr f} : ViolationO g m scope tr f → ViolationC g m scope tr f
  | ⟨o, b, v⟩ => ⟨o.context, boundC_of_boundO b, v.violation⟩

/-- No model has both outcomes. -/
theorem exclusiveO {g m scope scope' n tr f} (s : SafeO g m scope n) : ¬ ViolationO g m scope' tr f :=
  fun v => exclusiveC (safeC_of_safeO s) (violationC_of_violationO v)

/-- What `readO` accepts sets `symmetry`, to one type. -/
theorem readO_symmetry {g m o plan fs} (h : readO g m = .ok o) (p : prepare g m = .ok (plan, fs)) :
    grouping plan = .ok o.symmetry := by
  unfold readO at h
  rw [p] at h
  split at h <;> try contradiction
  dsimp only at h
  split at h <;> try contradiction
  rename_i s n shape e
  cases h
  unfold symmetryOf at e
  simp only [Bind.bind, Except.bind] at e
  split at e <;> try contradiction
  rename_i t k
  repeat' first
    | contradiction
    | (cases e; exact k)
    | split at e

end F0.V11
