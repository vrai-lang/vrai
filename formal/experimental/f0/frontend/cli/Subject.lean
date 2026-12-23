import Report

namespace Job
open F0.V11
set_option Elab.async false
set_option maxRecDepth 65536
set_option maxHeartbeats 0
set_option pp.maxSteps 300

-- Inputs and the elaborated program as literals. The kernel checks the
-- program against its own reading of the graph.
def subject : Surface.Graph := inputGraph% "graph.json"
def model : String := modelName%
def scope : F0.Canonical.Coverage := coverageOf%
def program : Program := programOf%
theorem bound : Bound subject model scope program := ⟨kernel_rfl%, kernel_rfl%⟩

end Job
