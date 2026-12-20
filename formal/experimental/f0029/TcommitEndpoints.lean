import FamilyCommitSafe
import FamilySlots

namespace F0029.Induction.Run
open Machine Pipeline.Surface

set_option maxRecDepth 32768
set_option maxHeartbeats 2000000
set_option Elab.async false

theorem checkedExport : ElabSafe (Tr.Frontend.tr raw.1) raw.2 :=
  rawElabSafe

theorem checkedCommit : ∀ n : Nat, 0 < n →
    ElabSafe (Tr.Frontend.tr (graphAt n)) "three_rms" :=
  tcommitElabSafe

theorem checkedManagers : graphAt 3 = raw.1 ∧ raw.2 = "three_rms" ∧
    ElabSafe (Tr.Frontend.tr raw.1) "three_rms" :=
  ⟨threeManagers.1, threeManagers.2.1, threeManagers.2.2.2⟩

run_cmd audit ``checkedExport
run_cmd audit ``slotAgreement
run_cmd audit ``checkedCommit
run_cmd audit ``checkedManagers
run_cmd audit ``commitPolicy
end F0029.Induction.Run
