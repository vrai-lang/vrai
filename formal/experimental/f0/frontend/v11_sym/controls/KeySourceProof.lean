import CanonicalQuote
import KeyReplay

open F0.V11 F0.V11.Sym.Keys

namespace KeySourceProof

def input : Surface.Graph := inputGraph% "graph.json"

theorem complete : SafeC input "two_threads" .full :=
  automatic_safe (by decide +kernel)

#print axioms complete

end KeySourceProof
