import FamilyMapSteps
import CanonicalQuote

namespace F0.V11.Family.MapControls
open MapSteps
set_option maxRecDepth 65536

def graph : Surface.Graph := inputGraph% "reservations.json"
def guarded : StepContext := steps% "reservations.json" "first_booking_wins"
def overwrite : StepContext := steps% "reservations.json" "booking_overwritten"

theorem guardedSteps : ∃ s, readS graph "first_booking_wins" = .ok s ∧ s.Holds := by
  refine ⟨guarded, kernel_rfl%, ?_⟩
  exact map_steps% "reservations.json" "first_booking_wins"

-- Different method name and unequal domain sizes. Neither is an input to the rule.
theorem renamedSteps : ∃ s, readS (inputGraph% "renamed.json") "guarded_insert" = .ok s ∧ s.Holds := by
  refine ⟨steps% "renamed.json" "guarded_insert", kernel_rfl%, ?_⟩
  exact map_steps% "renamed.json" "guarded_insert"

def booked (i : Nat) := state [pairOf (.con 0 []) (.con i [])]

theorem replaced : ViolationS graph "booking_overwritten" overwrite.context.base.scope
    [booked 1, booked 0, state []] (.stepPropertyFalse 0) :=
  violationS (s := overwrite) ⟨kernel_rfl%, rfl⟩ kernel_rfl%

end F0.V11.Family.MapControls
