import TransitionCheck
import EffectFrontiers

namespace SourceSem.Chunks.Rust
open Fixtures
set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 64000000

set_option profiler true in
#time theorem order_steps :
    remainingSteps (compareAt index initOrder "m" order.program order.rows orderRows 6 5)
      (order.rows.zip orderRows) 0 = true := by
  run_tac certifySteps initOrder "m" orderRows

#print axioms order_steps
run_cmd audit ``order_steps
end SourceSem.Chunks.Rust
