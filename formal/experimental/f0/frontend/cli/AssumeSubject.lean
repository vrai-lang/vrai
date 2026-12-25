import Report

namespace Job
open F0.V11
set_option Elab.async false
set_option maxRecDepth 65536
set_option maxHeartbeats 0
set_option pp.maxSteps 300

-- Inputs and the compiled assumptions as literals. The kernel checks them against its own reading of the graph.
def subject : Surface.Graph := inputGraph% "graph.json"
def model : String := modelName%
def context : AssumeContext := assumedOf%
theorem same : readA subject model = .ok context := kernel_rfl%

end Job
