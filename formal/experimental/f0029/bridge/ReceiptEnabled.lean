import ReceiptPolicy
import ReceiptRealized

namespace F0029.Bridge
open Induction.Run RustSearch
set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 2000000

/-- A positive production result with enabled deadlock checking cannot
    be relabeled as a #585 result, even at the original size. -/
theorem enabledExcludesReceipt {p : Packet} {r} (graph : p.graph = raw.1)
    (model : p.id.model = raw.2) : ¬ Established p r := by
  rintro ⟨a,_⟩
  have accepted := a.accepted
  rw [graph,model,← originalExport.1,acceptedAnchor] at accepted
  have disabled := (policies a).2
  rw [← Except.ok.inj accepted] at disabled
  exact Bool.noConfusion ((show (familyFull header.labels.length).model.M.deadlock = true
    by kernel_rfl).symm.trans disabled)

#print axioms enabledExcludesReceipt
run_cmd Induction.audit ``enabledExcludesReceipt
end F0029.Bridge
