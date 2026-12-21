import B1OrdinaryTactic
import B1V1Statement
import B1V1WrapperControls

namespace B1.V1.Scheduled.OrdinaryTests
open Sample
open scoped B1.OrdinaryProof

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 9000000
set_option cbv.maxSteps 1100000
set_option pp.maxSteps 160

-- Exactly the premise of Paired.checked for Block 11's second typed read.
theorem dieHard : Ordinary repeatedRead.packet.graph repeatedRead.packet.call := by
  b1_ordinary

#print axioms dieHard
end B1.V1.Scheduled.OrdinaryTests
