import CapturedClosure
import EffectFrontiers

namespace SourceSem.Chunks.Rust
open Fixtures Effects
set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 64000000

set_option profiler true in
#time theorem two_closed : checkSafe twoCounters "m" twoRows = true := by
  run_tac certifyIndexed twoCounters twoRows (key := ``index)

theorem two_captured : CapturedClosure twoCounters "m" two.program two.rows twoRows 625 :=
  consume two_agree two_closed (by decide +kernel)

#print axioms two_closed
#print axioms two_captured
run_cmd audit ``two_closed
run_cmd audit ``two_captured
#eval (twoCounters.entry, twoRows.length, edges twoCounters "m" twoRows)
end SourceSem.Chunks.Rust
