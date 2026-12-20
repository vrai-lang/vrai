import FamilyAgreement
import FamilySafetyTransfer

namespace F0029.Induction.Run
open Machine Pipeline

set_option maxRecDepth 32768
set_option maxHeartbeats 2000000
set_option Elab.async false

theorem familyAgreement (n : Nat) (pos : 0 < n) :
    Family.OutcomesAgree (familyFull n).meaning.model (instanceAtSize n pos).source := by
  refine ⟨rfl,?_,initialAgreement n pos,allOutcomes n pos,observationsAgreement n pos,?_⟩
  · change [] = (instanceAtSize n pos).source.assumptions
    kernel_rfl
  · change header.deadlock = (instanceAtSize n pos).source.frame.header.deadlock
    kernel_rfl

theorem productionIff (n : Nat) (pos : 0 < n) :
    Safe (familyModel n) ↔ (instanceAtSize n pos).source.safe :=
  (familyAgreement n pos).safe_iff

#print axioms familyAgreement
run_cmd audit ``familyAgreement
#print axioms productionIff
run_cmd audit ``productionIff
end F0029.Induction.Run
