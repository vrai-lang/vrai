import ReceiptGenerated
import FamilyFrontend

/- Discharge the only remaining translation goal on families with a
   production derivation. The derivation ends at FamilyFrontend. It does
   not need to supply an evaluation, induction or safety theorem. -/
namespace F0029.Bridge.Generated
open Induction.Run Pipeline.Surface
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 32768

theorem realized (n : Nat) (pos : 0 < n) : Realized n := by
  refine ⟨familyFull n,acceptedFull n pos,?_⟩
  have initial : (initialAction n).a = (candidate n).init := by domain_shape
  have next : (translatedAction n).a = (candidate n).next := by domain_shape
  have goals : (familyModel n).invs = (candidate n).invs := by domain_shape
  change familyModel n = candidate n
  unfold familyModel at goals ⊢
  dsimp only at goals
  rw [initial,next,goals]
  kernel_rfl

theorem everyPositive (n : Nat) (pos : 0 < n) :
    ElabSafe (Tr.Frontend.tr (graphAt n)) request.2 :=
  production n pos (realized n pos)

theorem originalVerdict : ElabSafe (Tr.Frontend.tr raw.1) raw.2 := by
  have h := everyPositive header.labels.length (of_decide_eq_true (by kernel_rfl))
  rw [original,originalExport.1] at h
  exact h

#print axioms realized
#print axioms everyPositive
#print axioms originalVerdict
run_cmd Induction.audit ``realized
run_cmd Induction.audit ``everyPositive
run_cmd Induction.audit ``originalVerdict
end F0029.Bridge.Generated
