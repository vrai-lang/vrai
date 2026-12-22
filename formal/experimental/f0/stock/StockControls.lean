import StockDiagnostic
import LedgerControls

namespace Stock
open SourceSem Ledger
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

def invalid : Surface.Graph := ledger_graph% "invalid.json"
def fault : Surface.Graph := ledger_graph% "fault.json"
def weakInput : Surface.Graph := ledger_graph% "weak.json"

theorem invalid_control :
    load (diagnostic invalid) "conserved" = .stop (.assumptionFalse 0) := by rfl

theorem overflow_control :
    Diagnostic fault (fun p => cancelFault p ∧ ¬ Obligations p) ∧
    Violation (diagnostic fault) "conserved" [row ⟨1,1⟩, row ⟨2,0⟩] .stepFault := by
  refine ⟨?_, checkViolation_sound (by decide +kernel)⟩
  apply check (by decide +kernel) (by decide +kernel) (by ledger_bridge)
  suffices h : cancelFault _ from
    ⟨h, fun o => h.2.1 (o.cancelDefined ⟨1,1⟩ h.1 (by decide))⟩
  normalize_program
  unfold cancelFault
  refine ⟨?_,?_,?_⟩ <;> ledger_arithmetic

theorem weak_control : Diagnostic weakInput (fun p => capacityGap p ∧ ¬ Obligations p) := by
  apply check (by decide +kernel) (by decide +kernel) (by ledger_bridge)
  suffices h : capacityGap _ from
    ⟨h, fun o => h.2.2 (o.capacity ⟨-1,3⟩ h.2.1)⟩
  normalize_program
  constructor
  · ledger_closure
  · ledger_arithmetic

end Stock
