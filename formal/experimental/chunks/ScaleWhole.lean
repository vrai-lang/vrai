import ScaleCover

namespace SourceSem.Chunks.Scale
set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 16000000

set_option profiler true in
#time theorem whole : checkSafe model "good" cover = true := by
  decide +kernel

#print axioms whole
run_cmd audit ``whole
end SourceSem.Chunks.Scale
