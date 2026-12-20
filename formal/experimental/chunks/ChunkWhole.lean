import ChunkPilot

namespace SourceSem.Chunks.Pilot
open Fixtures
set_option Elab.async false
set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

set_option profiler true in
#time theorem whole : checkSafe countersPilot "good" cover = true := by
  decide +kernel

#print axioms whole
run_cmd audit ``whole
end SourceSem.Chunks.Pilot
