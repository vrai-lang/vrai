import Pilot

namespace Job
open F0.Canonical SourceDraft Pilot
set_option Elab.async false
set_option maxRecDepth 65536
set_option maxHeartbeats 24000000
set_option pp.maxSteps 300

noncomputable def subject : Surface.Graph := inputGraph% "graph.json"
noncomputable def model : String := modelName%
noncomputable def context := contextOf subject model

-- Tactics only assemble the term. The kernel evaluates the source once,
-- while it checks this theorem, and shares the result among the premises.
theorem verified : Claim subject model (scope (omitted context.plan)) [] context.plan.pending .safe := by
  have bound : Bound subject model context.coverage context := bound (by kernel_eq)
  refine fromCanonical bound (scope_exact _) rfl ?_ (started (by kernel_eq)) (by kernel_eq) ?_
  · proveScope
  · proveSelected context bound

end Job
