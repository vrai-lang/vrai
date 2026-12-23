import Restrict

namespace Job
open F0.Constrained SourceSem
set_option Elab.async false
set_option maxRecDepth 65536
set_option maxHeartbeats 0
set_option pp.maxSteps 300

def subject : Surface.Graph := inputGraph% "graph.json"
def model : String := modelName%
def scope : F0.Canonical.Coverage := filteredCoverage%
def witness : F0.Constrained.Witness := constrainedWitness%

end Job
