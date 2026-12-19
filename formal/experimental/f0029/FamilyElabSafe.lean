import FamilyOutcomeTransfer
import ParametricStep

namespace F0029.Induction.Run
open Machine Pipeline.Surface

set_option maxRecDepth 32768
set_option maxHeartbeats 2000000
set_option Elab.async false

theorem sourceSafe (n : Nat) (pos : 0 < n) : (instanceAtSize n pos).source.safe := by
  obtain ⟨c,_,_,result⟩ := everySize n pos
  have same := Option.some.inj (result.checked.symm.trans (admitted n pos))
  subst c
  exact result.source

/-- The production plain-model verdict for the whole positive family.
The conclusion names the translator on the input graph. -/
theorem publishElabSafe (n : Nat) (pos : 0 < n) :
    ElabSafe (Tr.Frontend.tr (graphAt n)) "workers" := by
  rw [← originalRequest.2.2.1]
  exact Family.frontend_safe (Tr.tr_meaning_of_accept (acceptedFull n pos))
    (publishAgreement n pos) (sourceSafe n pos)

/-- The original two-worker export, including the supplied selection. -/
theorem rawElabSafe : ElabSafe (Tr.Frontend.tr raw.1) raw.2 := by
  rw [← originalExport.1,originalRequest.2.2.1]
  have h := publishElabSafe header.labels.length (of_decide_eq_true (by kernel_rfl))
  rw [original] at h
  exact h

#print axioms publishElabSafe
run_cmd audit ``publishElabSafe
#print axioms rawElabSafe
run_cmd audit ``rawElabSafe
end F0029.Induction.Run
