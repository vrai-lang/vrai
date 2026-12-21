import B1OrdinaryTactic
import B1V1Statement
import SurfaceQuote

namespace B1.V1.Scheduled.OrdinaryTests
open scoped B1.OrdinaryProof

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 9000000
set_option cbv.maxSteps 1100000
set_option pp.maxSteps 160

-- Rotor has a cover instead of an invariant trace. Use the original
-- graph export and the strict invocation retained by reservation-plan.
elab "orbitInput%" : term => do
  F0029.quoteGraph (← IO.FS.readFile "captures/orbit/graph.json")

def orbit : Surface.Graph := orbitInput%
def orbitCall : Scope.Invocation :=
  ⟨"orbit",[("experimental-certified-run",""),("experimental-require-certification",""),
    ("model","orbit"),("root",".")]⟩

theorem rotor : Ordinary orbit orbitCall := by
  b1_ordinary

#print axioms rotor
end B1.V1.Scheduled.OrdinaryTests
