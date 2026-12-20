import TwoCover

namespace SourceSem.Chunks.Effects.Two
open Fixtures
set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 64000000

elab "certify_two" : tactic => certifyIndexed twoCounters cover

set_option profiler true in
#time theorem closed : checkSafe twoCounters "m" cover = true := by
  certify_two

theorem safe : Safe twoCounters "m" ∧ cover.length = 625 ∧ cover.Nodup :=
  ⟨checkSafe_sound closed, count⟩

theorem mandatory {ctx starts} (ready : load twoCounters "m" = .ready ctx starts) :
    Closure ctx starts cover ∧
      ∀ v ∈ cover, Checks ctx v ∧ generated ctx.frame v = .ok (some (.verdict .holds)) :=
  allChecks closed (by decide +kernel) ready

#print axioms closed
#print axioms safe
#print axioms mandatory
run_cmd audit ``closed
run_cmd audit ``safe
run_cmd audit ``mandatory
end SourceSem.Chunks.Effects.Two
