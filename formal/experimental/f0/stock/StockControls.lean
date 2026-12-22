import StockDiagnostic
import LedgerControls

namespace Stock
open SourceSem Ledger InductiveFrame
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

def invalid : Surface.Graph := ledger_graph% "invalid.json"
def fault : Surface.Graph := ledger_graph% "fault.json"
def weakInput : Surface.Graph := ledger_graph% "weak.json"

theorem invalid_control :
    loadView invalid "conserved" = .ok (.stop (.assumptionFalse 0)) := by rfl

theorem overflow_control :
    Evidence fault (fun p => cancelFault p ∧ ¬ Obligations p) ∧
    (∃ p : Input fault, Violation (operational fault "conserved" (some p.metadata))
      "conserved" [row ⟨1,1⟩, row ⟨2,0⟩] .stepFault) := by
  refine ⟨?_, (input fault).get (by decide +kernel), checkViolation_sound (by decide +kernel)⟩
  apply check (by decide +kernel) (by decide +kernel) (by ledger_bridge) (fun _ => rfl)
  suffices h : cancelFault _ from
    ⟨h, fun o => h.2.1 (o.cancelDefined ⟨1,1⟩ h.1 (by decide))⟩
  normalize_program
  unfold cancelFault
  refine ⟨?_,?_,?_⟩ <;> ledger_arithmetic

theorem weak_control : Evidence weakInput (fun p => capacityGap p ∧ ¬ Obligations p) := by
  apply check (by decide +kernel) (by decide +kernel) (by ledger_bridge) (fun _ => rfl)
  suffices h : capacityGap _ from
    ⟨h, fun o => h.2.2 (o.capacity ⟨-1,3⟩ h.2.1)⟩
  normalize_program
  constructor
  · ledger_closure
  · ledger_arithmetic

end Stock
