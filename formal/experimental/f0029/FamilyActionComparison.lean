import FamilyActionEvidence
import FamilyAgreement

/-! Temporary compatibility check on the publish baseline. Only this side
imports the recording checker and the established production translation. -/

namespace F0029.Induction.Run
open Machine Pipeline TypedTLA

set_option maxRecDepth 32768
set_option maxHeartbeats 2000000
set_option Elab.async false

theorem comparedStep (n : Nat) (pos : 0 < n) :
    ∃ last, Routed n last ∧
      Surface.Tr.stepActOf (resultAt (labels n) last) stateShape route.next
        (Model.selfTy stateShape) true = .ok (translatedAction n) ∧
      ∀ v, evalActionM Surface.elabCfg (Model.env v) (translatedAction n).a =
        evalActionM machineCfg (Model.env v) (emittedNext n) := by
  obtain ⟨last,run,step⟩ := translated n pos
  exact ⟨last,run,step,fun v =>
    (allOutcomes n pos v).trans ((evidenceStep n pos).2.2.2 v).symm⟩

private def leadingLets : Action → Nat
  | .oneOf _ _ a => leadingLets a
  | .letAct _ _ a => leadingLets a + 1
  | _ => 0

/-- The evidence keeps the temporary argument and the formal. Production
uses one binding. Identifying their syntax would reject this input. -/
theorem publishBindings :
    header.labels.length = 2 ∧ leadingLets (emittedNext 2) = 2 ∧
    leadingLets (translatedAction 2).a = 1 ∧ emittedNext 2 ≠ (translatedAction 2).a := by
  have two : leadingLets (emittedNext 2) = 2 := by kernel_rfl
  have one : leadingLets (translatedAction 2).a = 1 := by kernel_rfl
  refine ⟨by kernel_rfl,two,one,fun same => ?_⟩
  rw [same,one] at two
  contradiction

#print axioms comparedStep
run_cmd audit ``comparedStep
#print axioms publishBindings
run_cmd audit ``publishBindings
end F0029.Induction.Run
