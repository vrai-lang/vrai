import ControlGraphs
import TwoCover
import OrderCover

/- These are separate from the two closure modules. The hypothetical
   rows below are certificate mutations, not reachable failures. -/
namespace SourceSem.Chunks.Effects.Control
open Fixtures
set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 16000000

/-- Each cover was proposed from its own graph and sorted independently. -/
theorem same_cover : Order.cover = Two.cover := rfl

/-- From the all-zero start, bump_left(1) crosses from block zero
    to position 125. All other first-step destinations precede 125. -/
def missing (g : Surface.Graph) (cover : List Val) : Bool :=
  match load g "m" with
  | .ready ctx [v] =>
    let w := state 1 0 0 0
    let short := cover.eraseIdx 125
    decide (v = state 0 0 0 0) && decide (w ∈ successors ctx v) &&
      decide (cover[125]? = some w) && decide (short.length = 624) &&
      decide (w ∉ short) && startsIn g "m" short &&
      indexedAt position g "m" cover v && !indexedAt position g "m" short v &&
      !checkAt g "m" short v && !checkSafe g "m" short
  | _ => false

theorem missing_successor :
    missing twoCounters Two.cover = true ∧ missing initOrder Order.cover = true :=
  ⟨by decide +kernel, by decide +kernel⟩

/-- Change only the second key of that successor. All 625 proposed
    indices still check. The value at index 125 no longer matches. -/
def collision (g : Surface.Graph) (cover : List Val) : Bool :=
  let altered := cover.set 125 (state 1 0 0 0 2)
  decide (altered.map position = List.range 625) && startsIn g "m" altered &&
    !indexedAt position g "m" altered (state 0 0 0 0) && !checkSafe g "m" altered

theorem wrong_value_same_index :
    collision twoCounters Two.cover = true ∧ collision initOrder Order.cover = true :=
  ⟨by decide +kernel, by decide +kernel⟩

/-- An extra key outside 0..2 leaves both actual keys readable.
    Provide every successor, isolating the generated slot as the cause. -/
def pastEnd : Val :=
  .record "State" ["left", "right", "cells"] (.ofList
    [cell 0, cell 0, .map (.ofList [.int 0, .int 1, .int 2]) (.ofList [cell 0, cell 0, cell 0])])

def keyFailure (g : Surface.Graph) : Bool :=
  match load g "m" with
  | .ready ctx _ =>
    let ws := successors ctx pastEnd
    let find := fun w => ws.findIdx (· = w)
    decide (ws.length = 5) && ws.all (fun w => decide (ws[find w]? = some w)) &&
      decide (generated ctx.frame pastEnd = .ok (some (.verdict .fails))) &&
      decide (diagnose ctx pastEnd = .ok (some (.predicateFalse 0))) &&
      !checkAt g "m" ws pastEnd && !indexedAt find g "m" ws pastEnd
  | _ => false

theorem key_out_of_range :
    keyFailure twoCounters = true ∧ keyFailure initOrder = true :=
  ⟨by decide +kernel, by decide +kernel⟩

/-- In the corpus all four counters start at zero. Use add(1) in
    the control so interchanging the two assignments becomes observable. -/
def exactStart (g : Surface.Graph) (want other : Val) : Bool :=
  match load g "m" with
  | .ready ctx [v] =>
    decide (v = want) && decide (diagnose ctx v = .ok none) &&
      startsIn g "m" [want] && !startsIn g "m" [other]
  | _ => false

theorem init_assignment :
    exactStart rightOne (state 0 1 0 0) (state 1 0 0 0) = true ∧
    exactStart leftOne (state 1 0 0 0) (state 0 1 0 0) = true :=
  ⟨by decide +kernel, by decide +kernel⟩

#print axioms same_cover
#print axioms missing_successor
#print axioms wrong_value_same_index
#print axioms key_out_of_range
#print axioms init_assignment
run_cmd audit ``same_cover
run_cmd audit ``missing_successor
run_cmd audit ``wrong_value_same_index
run_cmd audit ``key_out_of_range
run_cmd audit ``init_assignment
end SourceSem.Chunks.Effects.Control
