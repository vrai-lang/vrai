import FamilyPublishSafe
import FamilySlots

namespace F0029.Induction.Run
open Machine Pipeline.Surface

set_option maxRecDepth 32768
set_option maxHeartbeats 2000000
set_option Elab.async false

-- The verifier checks the imported constants against its own receipt contract.
theorem checkedExport : ElabSafe (Tr.Frontend.tr raw.1) raw.2 :=
  rawElabSafe

theorem checkedPublish : ∀ n : Nat, 0 < n →
    ElabSafe (Tr.Frontend.tr (graphAt n)) "workers" :=
  publishElabSafe

run_cmd audit ``checkedExport
run_cmd audit ``slotAgreement
run_cmd audit ``checkedPublish
end F0029.Induction.Run
