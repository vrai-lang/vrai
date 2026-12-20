import TransitionCheck
import EffectFrontiers

namespace SourceSem.Chunks.Rust
open Fixtures
set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 64000000

set_option profiler true in
#time theorem two_steps :
    remainingSteps (compareAt index twoCounters "m" two.program two.rows twoRows 6 5)
      (two.rows.zip twoRows) 0 = true := by
  run_tac certifySteps twoCounters "m" twoRows

#print axioms two_steps
run_cmd audit ``two_steps
end SourceSem.Chunks.Rust
