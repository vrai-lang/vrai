import FamilyStampSafe
import FamilySlots

namespace F0029.Induction.Run
open Machine Pipeline.Surface

set_option maxRecDepth 32768
set_option maxHeartbeats 2000000
set_option Elab.async false

theorem checkedExport : ElabSafe (Tr.Frontend.tr raw.1) raw.2 :=
  rawElabSafe

theorem checkedBounded : ∀ n : Nat, 0 < n →
    ElabSafe (Tr.Frontend.tr (graphAt n)) "workers" :=
  boundedPublishElabSafe

theorem checkedStamp (n : Nat) (pos : 0 < n) :
    (instanceAtSize n pos).source.index 0 = 1 ∧
    (familyFull n).invNames = ["(declared types)", "recorded"] ∧
    (familyFull n).model.M.invs = [stampTest.e, (goalTm n).e] ∧
    (familyFull n).inductiveInv = some [stampTest] ∧
    (familyFull n).model.M.deadlock = true := by
  obtain ⟨_, _, _, slot, _, inventory⟩ := stampSlots n pos
  exact ⟨slot, inventory⟩

run_cmd audit ``checkedExport
run_cmd audit ``checkedBounded
run_cmd audit ``checkedStamp
run_cmd audit ``stampAnchor
run_cmd audit ``slotAgreement
end F0029.Induction.Run
