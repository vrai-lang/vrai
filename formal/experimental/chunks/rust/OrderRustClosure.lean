import CapturedClosure
import EffectFrontiers

namespace SourceSem.Chunks.Rust
open Fixtures Effects
set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 64000000

set_option profiler true in
#time theorem order_closed : checkSafe initOrder "m" orderRows = true := by
  run_tac certifyIndexed initOrder orderRows (key := ``index)

theorem order_captured : CapturedClosure initOrder "m" order.program order.rows orderRows 625 :=
  consume order_agree order_closed (by decide +kernel)

#print axioms order_closed
#print axioms order_captured
run_cmd audit ``order_closed
run_cmd audit ``order_captured
#eval (initOrder.entry, orderRows.length, edges initOrder "m" orderRows)
end SourceSem.Chunks.Rust
