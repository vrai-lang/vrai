import TraceChanges
import TraceFrontier

/-! Experimental F0019 search over a decoded envelope. Preparation validates
the entire input before the first layer. The frontier owns path reversal,
the expansion budget and the distinction between failure and absence. -/

namespace F0.V11.TraceJoin
open TraceInput TraceChanges

set_option Elab.async false

/-- A false observation is a miss. A projection error invalidates the layer,
even if another change on this state already failed to match. -/
def reader (layout : Layout) (r : Row) (c : Change) : TraceFrontier.Reader :=
  fun v => match observe layout r c v with
    | .ok none => .ok true
    | .ok (some _) => .ok false
    | .error _ => .fault

def rows (plan : Plan) : List TraceFrontier.Row :=
  plan.envelope.rows.map fun r => r.changes.map fun c => some (reader plan.layout r c)

inductive Outcome where
  | unsupported (why : Reason)
  | searched (answer : TraceFrontier.Answer)
  deriving DecidableEq

/-- Input from Wire.decode. Inconclusive includes exhaustion and evaluation
failures. The frontier cannot distinguish their causes. -/
def joinTrace (g : Surface.Graph) (m : String) (e : Envelope) (limit : Nat) : Outcome :=
  match TraceChanges.prepare g m e with
  | .error why => .unsupported why
  | .ok plan => .searched (TraceFrontier.search plan.program limit (rows plan))

theorem resolve_rows (plan : Plan) :
    (rows plan).map TraceFrontier.resolve = plan.tests := by
  rw [rows, List.map_map]
  apply List.map_congr_left
  intro r _
  change TraceFrontier.resolve (r.changes.map fun c => some (reader plan.layout r c)) =
    r.changes.map (fun c v => match observe plan.layout r c v with
      | .ok none => true
      | _ => false)
  rw [TraceFrontier.resolve, List.map_map]
  apply List.map_congr_left
  intro c _
  funext v
  simp only [Function.comp_apply, TraceFrontier.readOne, reader]
  cases observe plan.layout r c v with
  | error => rfl
  | ok d => cases d <;> rfl

theorem searched_plan {g m e limit answer} (h : joinTrace g m e limit = .searched answer) :
    ∃ plan, TraceChanges.prepare g m e = .ok plan ∧
      TraceFrontier.search plan.program limit (rows plan) = answer := by
  unfold joinTrace at h
  split at h <;> try contradiction
  rename_i plan prepared
  exact ⟨plan, prepared, Outcome.searched.inj h⟩

theorem found_agrees {g m e limit states} (h : joinTrace g m e limit = .searched (.found states)) :
    TraceChanges.check g m e states = .agrees := by
  obtain ⟨plan, prepared, found⟩ := searched_plan h
  have ok := TraceFrontier.found_sound found
  rw [resolve_rows] at ok
  exact (prepared_agrees prepared ok).1

/-- Only a completed empty frontier excludes every clean legal path of
this length for the program and ordered tests of the prepared plan. -/
theorem noMatch_sound {g m e limit} (h : joinTrace g m e limit = .searched .noMatch) :
    ∃ plan, TraceChanges.prepare g m e = .ok plan ∧
      TraceFrontier.frontier plan.program limit (rows plan) = some [] ∧
      ¬ ∃ states, candidate plan.program plan.tests states = true := by
  obtain ⟨plan, prepared, missed⟩ := searched_plan h
  have absent := TraceFrontier.noMatch_sound missed
  rw [resolve_rows] at absent
  refine ⟨plan, prepared, ?_, absent⟩
  unfold TraceFrontier.search at missed
  split at missed <;> first | assumption | contradiction

theorem unsupported {g m e limit why} (h : TraceChanges.prepare g m e = .error why) :
    joinTrace g m e limit = .unsupported why := by
  rw [joinTrace, h]

/-- At any layer, failure to afford all proposals propagates through
every later row. Earlier and later here are in sweep's newest-first order. -/
theorem exhausted {g m e limit plan remaining paths}
    {earlier later : List TraceFrontier.Row} {r : TraceFrontier.Row}
    (prepared : TraceChanges.prepare g m e = .ok plan)
    (order : (rows plan).reverse = later ++ r :: earlier)
    (doneRows : TraceFrontier.sweep plan.program limit earlier = some (remaining, paths))
    (short : remaining < (paths.map fun tr => (TraceFrontier.choices plan.program tr).length).sum) :
    joinTrace g m e limit = .searched .inconclusive := by
  have stopped : TraceFrontier.sweep plan.program limit (later ++ r :: earlier) = none := by
    clear order
    induction later with
    | nil =>
      simp [TraceFrontier.sweep, doneRows, TraceFrontier.advance, Nat.not_le.mpr short]
    | cons _ _ ih => simp only [List.cons_append, TraceFrontier.sweep, ih]
  rw [← order] at stopped
  simp only [joinTrace, prepared, TraceFrontier.search]
  cases eq : rows plan with
  | nil => rfl
  | cons row rest =>
    rw [eq] at stopped
    simp only [TraceFrontier.frontier, stopped, ite_self]

open Lean in
run_cmd do
  for root in [``resolve_rows, ``searched_plan, ``found_agrees, ``noMatch_sound,
      ``unsupported, ``exhausted] do
    let axs ← collectAxioms root
    for ax in axs do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax} in {root}"
    logInfo m!"AXIOMS {root} {axs.toList}"

end F0.V11.TraceJoin
