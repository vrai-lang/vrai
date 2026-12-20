import ScaleCover
import SemVerdict

namespace SourceSem.Chunks.Scale
set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 16000000

elab "certify_scaled" : tactic => certify model "good" cover

set_option profiler true in
#time theorem chunked : checkSafe model "good" cover = true := by
  certify_scaled

theorem safe : Safe model "good" ∧ cover.length = 168 ∧ cover.Nodup :=
  ⟨checkSafe_sound chunked, count⟩

theorem mandatory {ctx starts v} (ready : load model "good" = .ready ctx starts)
    (r : Reachable ctx starts v) : Checks ctx v := by
  have ok := chunked
  rw [checkSafe, ready] at ok
  exact closure_mandatory (closedSafe_closure ok) r

#print axioms chunked
#print axioms safe
#print axioms mandatory
run_cmd audit ``safe
run_cmd audit ``mandatory
end SourceSem.Chunks.Scale
