import CanonicalQuote
import KeyCycles

open F0.V11 F0.V11.Sym.Cycles

namespace CycleSourceProof

def input : Surface.Graph := inputGraph% "graph.json"

-- SafeS judges the step setting still listed in the state loader's scope.
theorem complete : SafeS input "six" (.projected [("step_properties", 3)] []) :=
  automatic_safe (by decide +kernel)

#print axioms complete

end CycleSourceProof
