import OrderCover

namespace SourceSem.Chunks.Effects.Order
open Fixtures
set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 64000000

elab "certify_order" : tactic => certifyIndexed initOrder cover

set_option profiler true in
#time theorem closed : checkSafe initOrder "m" cover = true := by
  certify_order

theorem safe : Safe initOrder "m" ∧ cover.length = 625 ∧ cover.Nodup :=
  ⟨checkSafe_sound closed, count⟩

theorem mandatory {ctx starts} (ready : load initOrder "m" = .ready ctx starts) :
    Closure ctx starts cover ∧
      ∀ v ∈ cover, Checks ctx v ∧ generated ctx.frame v = .ok (some (.verdict .holds)) :=
  allChecks closed (by decide +kernel) ready

#print axioms closed
#print axioms safe
#print axioms mandatory
run_cmd audit ``closed
run_cmd audit ``safe
run_cmd audit ``mandatory
end SourceSem.Chunks.Effects.Order
