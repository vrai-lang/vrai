import TransitionAgreement
import OrderStepChecks
import OrderRustClosure

namespace SourceSem.Chunks.Rust
open Fixtures
set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 64000000

theorem order_transitions :
    TransitionAgreement initOrder "m" order.program order.rows orderRows 625 6 5 :=
  agreeTransitions order_captured (by decide +kernel) order_steps

#print axioms order_transitions
run_cmd audit ``order_transitions
end SourceSem.Chunks.Rust
