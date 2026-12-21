import PacketInput
import SourcePacket
import SourceColumns

namespace F0029.Indexed.Sample
open RustSearch
set_option maxRecDepth 32768
set_option maxHeartbeats 64000000

deriving instance Lean.ToExpr for B0.Term
deriving instance Lean.ToExpr for SourceColumns.Columns

elab "columnPlan%" : term => do
  let some q := selectReading Kernel.capture.1 | throwError "no B0 reading"
  return Lean.toExpr (SourceColumns.layout q.val)

noncomputable def selected := (selectReading packet).get (by decide +kernel)
noncomputable def columns : SourceColumns.Columns := columnPlan%

theorem exactColumns : columns = SourceColumns.layout selected.val := by kernel_rfl
#print axioms exactColumns
end F0029.Indexed.Sample
