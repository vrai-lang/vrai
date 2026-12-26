import Report
import V11Slice
import V11MapSlice
import V11Span

namespace Job
open F0.V11 SourceStatementV11
set_option Elab.async false
set_option maxRecDepth 65536
set_option maxHeartbeats 0
set_option pp.maxSteps 300

-- Inputs and the elaborated program as literals. The kernel checks the
-- program and its constraints against its own reading of the graph.
def subject : Surface.Graph := inputGraph% "graph.json"
def model : String := modelName%
def scope : F0.Canonical.Coverage := coverageOf%
def context : Context := contextOf%

end Job
