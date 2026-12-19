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

theorem familyMeaning (n : Nat) (pos : 0 < n) :
    (Tr.Frontend.tr (graphAt n)).meaning request.2 = .ok (familyFull n).meaning := by
  exact tr_meaning_of_accept (acceptedFull n pos)

theorem originalMeaning :
    (Tr.Frontend.tr raw.1).meaning raw.2 = .ok (familyFull header.labels.length).meaning := by
  rw [← originalExport.1]
  exact tr_meaning_of_accept acceptedAnchor

#print axioms originalExport
run_cmd audit ``originalExport
#print axioms familyMeaning
run_cmd audit ``familyMeaning
#print axioms originalMeaning
run_cmd audit ``originalMeaning
end F0029.Induction.Run
