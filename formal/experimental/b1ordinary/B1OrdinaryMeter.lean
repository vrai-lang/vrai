import B1OrdinaryTactic
import B1V1Statement
import B1V1Samples

namespace B1.V1.Scheduled.OrdinaryTests
open Sample
open scoped B1.OrdinaryProof

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 9000000
set_option cbv.maxSteps 1100000
set_option pp.maxSteps 160

-- The unscheduled impl-first graph, including the unused method.
theorem meter : Ordinary front.graph (call front) := by
  b1_ordinary

#print axioms meter
end B1.V1.Scheduled.OrdinaryTests
