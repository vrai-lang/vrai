import ChunkPlan
import SemFixtures

namespace SourceSem.Chunks.Pilot
open Fixtures
set_option Elab.async false
set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

/- Quote the untrusted BFS proposal once. Neither checker imports a
   successful verdict or evaluates the search to prove safety. -/
def cover : List Val := by_elab return Lean.toExpr (reach countersPilot "good" 256)

theorem count : cover.length = 70 ∧ cover.Nodup := by decide +kernel

#print axioms count
run_cmd audit ``count
#eval edges countersPilot "good" cover
end SourceSem.Chunks.Pilot
