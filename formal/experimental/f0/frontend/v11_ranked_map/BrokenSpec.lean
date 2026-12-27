import RankedMapInput
open F0.V11
set_option maxRecDepth 65536
set_option maxHeartbeats 0

def mutant : Surface.Graph := inputGraph% "graph.json"
def original : Surface.Graph := inputGraph% "original.json"

-- Refuse the spec entry while the original property and its level still resolve.
def propertySource (g : Surface.Graph) : Option RankSource :=
  (rankedOf g "small_live" 1).toOption.map (·.2.source)

example : (propertySource mutant).isSome = true := kernel_rfl%
example : propertySource mutant = propertySource original := kernel_rfl%
example : SpecRank.read mutant "small_live" = none := kernel_rfl%
