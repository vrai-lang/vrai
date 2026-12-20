import ChunkPilot
import SemVerdict

namespace SourceSem.Chunks.Pilot
open Fixtures
set_option Elab.async false
set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

elab "certify_pilot" : tactic => certify countersPilot "good" cover

set_option profiler true in
#time theorem chunked : checkSafe countersPilot "good" cover = true := by
  certify_pilot

theorem mandatory {ctx starts v} (ready : load countersPilot "good" = .ready ctx starts)
    (r : Reachable ctx starts v) : Checks ctx v := by
  have ok := chunked
  rw [checkSafe, ready] at ok
  exact closure_mandatory (closedSafe_closure ok) r

theorem safe : Safe countersPilot "good" ∧ cover.length = 70 :=
  ⟨checkSafe_sound chunked, count.1⟩

#print axioms chunked
#print axioms safe
#print axioms mandatory
run_cmd audit ``safe
run_cmd audit ``mandatory
end SourceSem.Chunks.Pilot
