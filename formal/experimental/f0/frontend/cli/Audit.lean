import Verify
import Release

set_option maxRecDepth 65536
set_option maxHeartbeats 24000000
set_option pp.maxSteps 300

-- Rebind the compiled theorem to a second read of the inputs and the evidence.
example : claim% := Job.verified

run_cmd Release.release ``Job.verified
