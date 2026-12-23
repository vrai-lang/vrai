import Subject

namespace Job
open Frontend.BoundFinite
set_option Elab.async false
set_option maxRecDepth 65536
set_option maxHeartbeats 24000000
set_option pp.maxSteps 300

-- Every successor and diagnostic of consecutive states of the candidate.
theorem slice@first@ : piece subject model (Pilot.states candidate) slots @first@ @width@ = true := by kernel_eq

end Job
