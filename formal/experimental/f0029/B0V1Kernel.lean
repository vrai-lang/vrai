import B0V1Packet
import B0V1Plain
import RustSearchQuotation

/-! Private source provider. The installed driver does not select it. -/
namespace F0029.RustSearch
open B0.V1

elab "rustCapture%" : term => quoteCapture fun p => do return (← components p).val
scoped notation "packetContract%" => B0.V1.CheckedPacket B0.V1.contract

namespace Kernel
open Surface Surface.Check

def proposedPacket : Packet × Result := rustCapture%

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 9000000
set_option cbv.maxSteps 1100000
set_option pp.maxSteps 280
attribute [local cbv_opaque] String.hash Std.HashMap.toList
theorem boolFn (body : Block) : fnBlock body .bool = block body (some .bool) := rfl
attribute [local cbv_eval] boolFn exprBodyAt.eq_def binaryAt.eq_def defaultBinaryAt.eq_def
  pairAt.eq_def pairRhsAt.eq_def binaryValuesAt.eq_def methodExprAt.eq_def
  bindersAt.eq_def blockAt.eq_def stepAt.eq_def stepBranchAt.eq_def mapOfAt.eq_def
  actionCallAt.eq_def callArgsAt.eq_def stepBlockAt.eq_def stepStmtAt.eq_def

attribute [local cbv_opaque] markRecursion

theorem checked : ordinary proposedPacket.1.graph proposedPacket.1.id.model := by
  apply plainB_iff.mp
  conv => cbv
  have mark (s : St) (h : s.refs = {}) : Check.markRecursion s = .ok ((),s) := noCalls s h
  rw [mark _ (by rfl)]
  rfl

set_option maxHeartbeats 64000000

theorem established : CheckedPacket contract proposedPacket.1 proposedPacket.2 :=
  checkedPacket checked (by decide +kernel)

end Kernel
end F0029.RustSearch
