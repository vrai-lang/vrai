import EffectInputs
import EffectPlan

namespace SourceSem.Chunks.Effects.Two
open Fixtures
set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 16000000

def cover : List Val := by_elab return Lean.toExpr (proposal twoCounters)

theorem count : cover.length = 625 ∧ cover.Nodup :=
  dense position (by decide +kernel)

#print axioms count
run_cmd audit ``count
#eval (twoCounters.entry, cover.length, edges twoCounters "m" cover)
end SourceSem.Chunks.Effects.Two
