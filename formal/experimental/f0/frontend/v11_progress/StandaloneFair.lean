import ContinuationStatementV11
import ProgressProve
import V11FairRefineQuote

/-! A second proof of the standalone continuation obligation. The safety
induction gives the shape of each reachable state. Each expanded fair
action must run without fault on that shape and each change must be
available through next. The scheduler serves all clauses on one run. -/
namespace ContinuationStatementV11
open F0.V11 F0.V11.Sym F0.V11.Progress

/-- Predicate numbers belong to their own program. When following an
action on the fairness table use just the proved shape and its bounds. -/
def shapeOnly (h : Hint) : Hint := { h with preds := [] }

theorem symbolic {g m scope i} {c : Context} (h : Hint) {frames cert pick subs t}
    (around : Loads.AroundC g m c i) (same : c.base.scope = scope)
    (starts : startCheck c h i frames cert pick subs = true) (body : stepCheck c h t = true)
    {instances : List Instance} {f : Fairness}
    (declared : ∀ p, readC g m = .ok p →
      read g m = some (instances, ⟨⟨⟨p, p.base, none, []⟩, [], []⟩, f, [], []⟩))
    (free : c.constraints = [])
    (service : Serves c (shapeOnly h) f f.clauses) :
    ∃ x, read g m = some (instances, x) ∧ Checked x := by
  obtain ⟨raw, _, _, bound, _, inside⟩ := Sym.covers h around same starts body
  let p := Loads.startAt c raw
  refine ⟨_, declared p bound.1, ?_⟩
  change ∀ v, Reached p.base v → f.Answers v ∧ Continues p.base f v
  have inv : ∀ v, Reached p.base v → Inside c h v :=
    fun v r => inside v (within_reached (c := p) free r)
  have hint : hinted c (shapeOnly h) = true := by simp [hinted, shapeOnly, free]
  have run := fun v (r : Reached p.base v) =>
    serves_sound hint (v := v) ⟨(inv v r).1, fun _ mem => by cases mem⟩ service
  have answers : ∀ v, Reached p.base v → f.Answers v := by
    intro v r l mem
    obtain ⟨_, ran, _⟩ := run v r l mem
    exact ⟨_, changes_of ran⟩
  intro v r
  refine ⟨answers v r, serves (I := Reached p.base) answers ?_ (fun _ a _ b => .step a b) r⟩
  intro a ha l mem w take
  obtain ⟨ws, ran, all⟩ := run a ha l mem
  obtain ⟨hit, changed⟩ := (takes_of ran).mp take
  have clean := steps_ok free body
  obtain ⟨us, look, _⟩ := clean a (inv a ha)
  have next := transition_var.symm.trans (look_clean look)
  obtain ⟨_, m, rfl⟩ := (all w hit).resolve_left changed us false next
  exact (steps_of clean (inv a ha) next).mpr m

open Lean Elab Term

/-- Quote the instances and their actions. The proof separately binds them
to the source and to the context from the safety proof. -/
elab "standalone% " path:str model:str : term => do
  let some (instances, c) := read (← graphFile path.getString) model.getString
    | throwError "no standalone fairness"
  return toExpr (instances, c.fairness)

end ContinuationStatementV11
