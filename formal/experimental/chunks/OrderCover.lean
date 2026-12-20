import EffectInputs
import EffectPlan

namespace SourceSem.Chunks.Effects.Order
open Fixtures
set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 16000000

def cover : List Val := by_elab return Lean.toExpr (proposal initOrder)

theorem count : cover.length = 625 ∧ cover.Nodup :=
  dense position (by decide +kernel)

#print axioms count
run_cmd audit ``count
#eval (initOrder.entry, cover.length, edges initOrder "m" cover)
end SourceSem.Chunks.Effects.Order
