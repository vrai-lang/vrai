import FamilyStampSafe
import FamilySlots

namespace F0029.Induction.Run
open _root_.Surface Family.Decl Pipeline.Surface Pipeline.Surface.Tr

set_option maxRecDepth 32768
set_option maxHeartbeats 2000000
set_option Elab.async false

theorem checkedExport : ElabSafe (Tr.Frontend.tr raw.1) raw.2 :=
  rawElabSafe

theorem checkedBounded : ∀ n : Nat, 0 < n →
    ElabSafe (Tr.Frontend.tr (graphAt n)) "workers" :=
  boundedPublishElabSafe

-- Check the full imported type directly. Destructuring its equalities
-- during elaboration can force reduction of the entire translated model.
theorem checkedStamp : ∀ (n : Nat) (pos : 0 < n),
    request.2 = "workers" ∧ header.labels.length = 2 ∧
    header.invs.map key = ["State::recorded"] ∧
    (instanceAtSize n pos).source.index 0 = 1 ∧
    Tr.accept (graphAt n) "workers" = .ok (familyFull n) ∧
    (familyFull n).invNames = ["(declared types)", "recorded"] ∧
    (familyFull n).model.M.invs = [stampTest.e, (goalTm n).e] ∧
    (familyFull n).inductiveInv = some [stampTest] ∧
    (familyFull n).model.M.deadlock = true :=
  stampSlots

run_cmd audit ``checkedExport
run_cmd audit ``checkedBounded
run_cmd audit ``checkedStamp
run_cmd audit ``stampAnchor
run_cmd audit ``slotAgreement
end F0029.Induction.Run
