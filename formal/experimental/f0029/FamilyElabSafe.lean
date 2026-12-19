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
theorem familyElabSafe (n : Nat) (pos : 0 < n) :
    ElabSafe (Tr.Frontend.tr (graphAt n)) request.2 := by
  exact Family.frontend_safe (Tr.tr_meaning_of_accept (acceptedFull n pos))
    (familyAgreement n pos) (sourceSafe n pos)

/-- The original export, including the supplied selection. -/
theorem rawElabSafe : ElabSafe (Tr.Frontend.tr raw.1) raw.2 := by
  rw [← originalExport.1]
  have h := familyElabSafe header.labels.length (of_decide_eq_true (by kernel_rfl))
  rw [original] at h
  exact h

#print axioms familyElabSafe
run_cmd audit ``familyElabSafe
#print axioms rawElabSafe
run_cmd audit ``rawElabSafe
end F0029.Induction.Run
