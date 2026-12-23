import Pilot

namespace Job
open Pilot
set_option Elab.async false
set_option maxRecDepth 65536
set_option maxHeartbeats 24000000
set_option pp.maxSteps 300

-- Inputs and untrusted proposals as literals. No claim is made here.
noncomputable def subject : Surface.Graph := inputGraph% "graph.json"
noncomputable def model : String := modelName%
noncomputable def context := contextOf subject model
def candidate : Option Frontend.Finite.Witness := proposal%
noncomputable def slots : List (List Nat) := slots%

end Job
