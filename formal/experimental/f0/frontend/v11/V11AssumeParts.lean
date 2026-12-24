import V11AssumeQuote
import V11AssumeCert
import CanonicalQuote

/-!
# The corpus models whose assumptions are proved in pieces

Every module that `controls/assume/wide.py` writes is about these contexts. `V11AssumeWide` puts the modules
together. The graphs are beside it.
-/

namespace F0.V11.AssumeWide
set_option Elab.async false
set_option maxRecDepth 65536

def stones : Surface.Graph := inputGraph% "stones.json"
def closure : Surface.Graph := inputGraph% "transitive_closure.json"
def reachability : Surface.Graph := inputGraph% "reachability_test.json"

def stonesContext : AssumeContext := assume% "stones.json" "forty_pounds"
def closureContext : AssumeContext := assume% "transitive_closure.json" "up_to_three"
def reachabilityContext : AssumeContext := assume% "reachability_test.json" "all_graphs"

theorem stonesBound : readA stones "forty_pounds" = .ok stonesContext := kernel_rfl%
theorem closureBound : readA closure "up_to_three" = .ok closureContext := kernel_rfl%
theorem reachabilityBound : readA reachability "all_graphs" = .ok reachabilityContext := kernel_rfl%

end F0.V11.AssumeWide
