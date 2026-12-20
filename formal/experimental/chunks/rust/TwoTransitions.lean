import TransitionAgreement
import TwoStepChecks
import TwoRustClosure

namespace SourceSem.Chunks.Rust
open Fixtures
set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 64000000

theorem two_transitions :
    TransitionAgreement twoCounters "m" two.program two.rows twoRows 625 6 5 :=
  agreeTransitions two_captured (by decide +kernel) two_steps

#print axioms two_transitions
run_cmd audit ``two_transitions
end SourceSem.Chunks.Rust
