import ActionPairAudit
import ActionReplay
import ActionReject

namespace B1.V1.Actions.Exports
open Lean F0029.B0.V1.Inventory
set_option maxHeartbeats 64000000

-- Keep the finite replay out of the universal derivation.
run_cmd Audit.verify ``emitted ([``actions,``fromFrame,``formed,``frame,
  ``B1.V1.crossing,``SourceSem.step,``F0029.Frame.selectInput] ++ Audit.path)
run_cmd do
  let used ← constants (← getEnv) ``emitted
  for n in [``replay,``points,``expected,``reached,``disabled,``declarations] do
    if used.contains n then throwError "test premise {n} in action proof"

run_cmd requireClean ``replay "replay"
run_cmd requireClean ``declarations "declarations"
run_cmd requireClean ``insufficient "insufficient"

#print axioms actions
#print axioms emitted
#print axioms initialization
#print axioms disabled
#print axioms reached
#print axioms boundary
#print axioms replay
#print axioms order
#print axioms declarations
#print axioms insufficient

end B1.V1.Actions.Exports
