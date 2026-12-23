import Verify
import PilotAudit

set_option maxRecDepth 65536
set_option maxHeartbeats 24000000
set_option pp.maxSteps 300

-- Rebind the compiled theorem to a second read of the requested graph and name.
example : SourceDraft.Claim (inputGraph% "graph.json") modelName% (Pilot.scope (SourceDraft.omitted Job.context.plan))
    [] Job.context.plan.pending (Pilot.verdict Job.candidate) := Job.verified

run_cmd Pilot.release ``Job.verified Job.candidate
