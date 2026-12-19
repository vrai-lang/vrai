import FamilyAcceptedFull
import Pipeline.Surface.Tr.Reading

namespace F0029.Induction.Run
open _root_.Surface Family.Decl Pipeline.Surface Pipeline.Surface.Tr

set_option maxRecDepth 32768
set_option maxHeartbeats 2000000
set_option Elab.async false

/-- The induction view coincides with the actual driver export. -/
theorem originalExport : request = raw ∧ subjects.auxiliary = [] :=
  ⟨by kernel_rfl,by kernel_rfl⟩

theorem publishMeaning (n : Nat) (pos : 0 < n) :
    (Tr.Frontend.tr (graphAt n)).meaning "workers" = .ok (publishFull n).meaning := by
  rw [← originalRequest.2.2.1]
  exact tr_meaning_of_accept (acceptedFull n pos)

theorem originalMeaning :
    (Tr.Frontend.tr raw.1).meaning raw.2 = .ok (publishFull 2).meaning := by
  rw [← originalExport.1]
  exact tr_meaning_of_accept acceptedAnchor

#print axioms originalExport
run_cmd audit ``originalExport
#print axioms publishMeaning
run_cmd audit ``publishMeaning
#print axioms originalMeaning
run_cmd audit ``originalMeaning
end F0029.Induction.Run
