import SourceAdapters
import PilotData

namespace Pilot
open F0.Canonical Frontend SourceDraft SourceSem

def scope (xs : List Setting) : Scope :=
  match xs with
  | [] => .Full
  | x :: xs => .Projected x xs

def report (c : Context) : Lean.Json :=
  let requests := c.plan.pending.map fun r =>
    (r.position, r.request.spec.segments.map (·.text), r.request.map.segments.map (·.text))
  Lean.Json.mkObj [("omitted",Lean.toJson (omitted c.plan)), ("pending",Lean.toJson requests)]

/-- The engine for one job, with its untrusted plan. A supplied witness
    always selects replay. No engine is retried after another one fails. -/
inductive Strategy where
  | finite
  | tuple (p : TupleProof.Program)
  | map (p : TupleProof.FiniteMap.Plan)
  | dispatch (p : TupleProof.Dispatch.Plan)
  | scatter
  | timer

def Strategy.name : Strategy → String
  | .finite => "finite"
  | .tuple _ => "tuple"
  | .map _ => "map"
  | .dispatch _ => "dispatch"
  | .scatter => "scatter"
  | .timer => "timer"

def strategy (c : Context) (w : Option Finite.Witness) : Strategy :=
  if w.isSome then .finite else
  match TupleProof.selectContext c.ctx c.starts with
  | some (.tuple p) => .tuple p
  | some (.finiteMap p) => .map p
  | some (.dispatch p none) => .dispatch p
  | _ =>
    if (TupleProof.Scatter.select c).isSome then .scatter else
    if (TupleProof.Timer.select c).isSome then .timer else .finite

def verdict : Option Finite.Witness → Outcome
  | none => .safe
  | some w => outcome w

/-- Total, so one evaluation of the reader inside the final theorem can
    justify both the context and every fact about it. -/
def contextOf (g : Surface.Graph) (m : String) : Context := (read g m).toOption.getD default

theorem bound {g m} (ok : (read g m).toOption.isSome = true) :
    Bound g m (contextOf g m).coverage (contextOf g m) := by
  refine ⟨?_,rfl⟩
  unfold contextOf
  cases h : read g m with
  | ok c => rfl
  | error => rw [h] at ok; cases ok

theorem scope_exact (xs) : (scope xs).omitted = xs := by
  cases xs <;> rfl

theorem projected {xs} (h : xs.isEmpty = false) {p : Prop} (full : scope xs = .Full) : p := by
  cases xs <;> contradiction

theorem started {c : Context} (h : c.starts.isEmpty = false) : c.starts ≠ [] := by
  intro e; rw [e] at h; cases h

/-- Slots locate each start and successor in the closure. They only save
    the kernel a search. A trace needs none. -/
def accepted (g : Surface.Graph) (m : String) (coverage : Coverage) (slots : List (List Nat)) :
    Option Finite.Witness → Bool
  | some w => if w.failure.isNone then BoundFinite.fast g m coverage w slots
      else BoundFinite.verify g m coverage w
  | none => false

private theorem replayed {g m coverage w} (ok : BoundFinite.verify g m coverage w = true) :
    result g m coverage (verdict (some w)) := by
  have h := BoundFinite.canonical ok
  unfold verdict outcome
  split at h <;> simp_all only [result]

theorem finite {g m coverage slots o} (ok : accepted g m coverage slots o = true) :
    result g m coverage (verdict o) := by
  cases o with
  | none => cases ok
  | some w =>
    dsimp only [accepted] at ok
    by_cases safe : w.failure.isNone = true
    · exact replayed (BoundFinite.checkedFast ((ite_eq_left safe).symm.trans ok))
    · exact replayed ((ite_eq_right safe).symm.trans ok)

def states : Option Finite.Witness → List Val
  | some w => w.states
  | none => []

/-- The part of a closure check that no slice covers. -/
def framed (g : Surface.Graph) (m : String) (coverage : Coverage) (slots : List (List Nat))
    (n : Nat) : Option Finite.Witness → Bool
  | some w => !slots.isEmpty && BoundFinite.base g m coverage w slots n
  | none => false

theorem sliced {g m coverage slots n o} (ok : framed g m coverage slots n o = true)
    (all : BoundFinite.piece g m (states o) slots 0 n = true) : result g m coverage (verdict o) := by
  cases o with
  | none => cases ok
  | some w =>
    simp only [framed,Bool.and_eq_true] at ok
    exact replayed (BoundFinite.finish ok.2 all (by rintro rfl; cases ok.1))

def readModel : IO String := IO.FS.readFile "model"

elab "modelName%" : term => return Lean.toExpr (← readModel)

def select : IO Context := do
  let g ← IO.ofExcept (Lean.Json.parse (← IO.FS.readFile "graph.json") >>= Surface.decodeGraph)
  let .ok c := read g (← readModel) | throw (IO.userError "unsupported")
  return c

def packet (c : Context) (w : Option Finite.Witness) : Lean.Json :=
  Lean.Json.mkObj [("model", .str c.model), ("scope", report c),
    ("strategy",.str (strategy c w).name), ("witness", Lean.toJson w)]

def readCandidate : IO (Option Finite.Witness) := do
  let data ← IO.FS.readFile "candidate.json"
  IO.ofExcept (Lean.Json.parse data >>= Lean.fromJson?)

elab "proposal%" : term => return Lean.toExpr (← readCandidate)

open Lean.Elab.Tactic in
elab "proveScope" : tactic => do
  if (omitted (← select).plan).isEmpty then
    evalTactic (← `(tactic| (intro _; exact ⟨by kernel_eq,by kernel_eq,by kernel_eq⟩)))
  else evalTactic (← `(tactic| exact projected (by kernel_eq)))

open Lean in
/-- Join every imported slice theorem in order. A gap or overlap does not
    typecheck, and `sliced` requires the total to be the whole closure. -/
def slices : Elab.Tactic.TacticM (Option (Nat × Term)) := do
  let env ← getEnv
  let mut done := 0
  let mut all : Option Term := none
  while let some c := env.find? (.str `Job s!"slice{done}") do
    let some n := (c.type.eq?.map fun (_,a,_) => a.appArg!).bind (·.nat?) | throwError "slice width"
    let here := mkIdent (.str `Job s!"slice{done}")
    all := some (← match all with
      | none => `($here)
      | some before => `(BoundFinite.combine (n := $(quote done)) (k := $(quote n)) $before $here))
    done := done + n
  return all.map (done,·)

macro "prove_scatter " c:ident b:ident : tactic => `(tactic| (
  have hit : (TupleProof.Scatter.proposeLayout $c).isSome = true := by kernel_eq
  apply TupleProof.Scatter.establish (l := (TupleProof.Scatter.proposeLayout $c).get hit) $b
  scatter_kernel $c ((TupleProof.Scatter.proposeLayout $c).get hit)))

macro "prove_timer " c:ident b:ident : tactic => `(tactic| (
  have hit : (TupleProof.Timer.proposeLayout $c).isSome = true := by kernel_eq
  apply TupleProof.Timer.establish (l := (TupleProof.Timer.proposeLayout $c).get hit) $b
  timer_kernel))

-- Each plan is a literal. The kernel compares it with the open source
-- equations, so a wrong or tampered plan cannot produce a theorem.
open Lean Lean.Elab.Tactic in
elab "proveSelected " c:ident b:ident : tactic => do
  let quoted {α} [ToExpr α] (a : α) := Lean.Elab.Term.exprToSyntax (toExpr a)
  match strategy (← select) (← readCandidate) with
  | .tuple p =>
    let p ← quoted p
    evalTactic (← `(tactic| (
      apply TupleProof.liftCanonical $b
      apply TupleProof.establishContext (p := $p)
      · tuple_kernel
      · constructor <;> tuple_arith)))
  | .map p =>
    let p ← quoted p
    evalTactic (← `(tactic| (
      apply TupleProof.liftCanonical $b
      apply TupleProof.FiniteMap.establishContext $p (by kernel_eq) (by kernel_eq) (by kernel_eq)
      · unfold TupleProof.FiniteMap.Plan.source
        repeat' intro
        exact ⟨by kernel_eq,by kernel_eq⟩
      · kernel_eq)))
  | .dispatch p =>
    let p ← quoted p
    evalTactic (← `(tactic| (
      apply TupleProof.liftCanonical $b
      apply TupleProof.Dispatch.establishContext (p := $p)
      · intro x; exact ⟨by kernel_eq,by kernel_eq⟩
      · kernel_eq)))
  | .scatter => evalTactic (← `(tactic| prove_scatter $c $b))
  | .timer => evalTactic (← `(tactic| prove_timer $c $b))
  | .finite => match ← slices with
    | none => evalTactic (← `(tactic| exact finite (slots := $(mkIdent `Job.slots)) (by kernel_eq)))
    | some (n,all) => evalTactic (← `(tactic|
        exact sliced (slots := $(mkIdent `Job.slots)) (n := $(quote n)) (by kernel_eq) $all))

end Pilot
