import TraceJoin
import CanonicalQuote

namespace F0.V11.TraceJoin.Controls
open TraceChanges

set_option Elab.async false
set_option maxRecDepth 65536
set_option maxHeartbeats 2000000

def component : Surface.Graph := inputGraph% "component.json"
def forked : Surface.Graph := inputGraph% "forked.json"

def toggle (z : Int) : V := .con 0 [.con 0 [.int 3, .int z]]
def toggled := [toggle 0, toggle 1]
def frame (stamp x z : Int) : V := .con 0 [.int stamp, .con 0 [.int x, .int 6, .int z]]
def start := frame 0 5 7
def left := frame 1 8 7
def right := frame 1 5 9

def mixed : Envelope := changes% "mixed.changes.json"
def rightOnly : Envelope := changes% "right.changes.json"

-- Compare the full chronological witness, including unobserved columns.
def trials : List (String × Outcome × Outcome) :=
  let original := fun e => joinTrace component "component_ok" e 2
  let fork := fun e => joinTrace forked "forked" e 3
  [("hole_ok", original (changes% "hole_ok.changes.json"), .searched (.found toggled)),
   ("hole_bad", original (changes% "hole_bad.changes.json"), .searched .noMatch),
   ("component_ok", original (changes% "component_ok.changes.json"), .searched (.found toggled)),
   ("component_bad", original (changes% "component_bad.changes.json"), .searched .noMatch),
   ("empty", original (changes% "empty.changes.json"), .searched .noMatch),
   ("late", original (changes% "late.changes.json"), .unsupported .bounds),
   ("left", fork (changes% "left.changes.json"), .searched (.found [start, left])),
   ("right", fork rightOnly, .searched (.found [start, right])),
   ("mixed", fork mixed, .searched .noMatch),
   ("short_mixed", joinTrace forked "forked" mixed 2, .searched .inconclusive),
   ("short_right", joinTrace forked "forked" rightOnly 2, .searched .inconclusive)]

def describe : Outcome → String
  | .unsupported why => s!"unsupported {repr why}"
  | .searched .noMatch => "noMatch"
  | .searched .inconclusive => "inconclusive"
  | .searched (.found states) =>
    if states = toggled then "found toggle 0 → 1"
    else if states = [start, left] then "found start → left"
    else if states = [start, right] then "found start → right"
    else "found unexpected path"

open Lean in
run_cmd do
  for (name, actual, expected) in trials do
    if actual = expected then
      logInfo m!"PASS {name} {describe actual}"
    else
      logError m!"FAIL {name} expected {describe expected} got {describe actual}"

theorem joined_logs :
    trials.all (fun t => decide (t.2.1 = t.2.2)) = true := by decide +kernel

-- Check the order seen by the actual search and independently replay both
-- proposed witnesses. Neither can explain the entire mixed row.
def branches : Bool :=
  match TraceChanges.prepare forked "forked" mixed with
  | .error _ => false
  | .ok plan =>
    decide (plan.program.starts = [start]) &&
    decide (legal.steps plan.program start = [left, right]) &&
    decide (TraceChanges.check forked "forked" rightOnly [start, right] = .agrees) &&
    [left, right].all fun v => match TraceChanges.check forked "forked" mixed [start, v] with
      | .differs _ => true
      | _ => false

theorem second_successor : branches = true := by decide +kernel

-- Even a statically valid change can be applied to an unprojectable state.
-- It must invalidate the layer rather than contribute a false test.
def badState : Bool :=
  match TraceChanges.prepare forked "forked" mixed with
  | .error _ => false
  | .ok plan => match rows plan with
    | (some f :: _) :: _ => match f (.int 0) with
      | .fault => true
      | _ => false
    | _ => false

theorem projection_fault : badState = true := by decide +kernel

open Lean in
run_cmd do
  for root in [``joined_logs, ``second_successor, ``projection_fault] do
    let axs ← collectAxioms root
    for ax in axs do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax} in {root}"
    logInfo m!"AXIOMS {root} {axs.toList}"

end F0.V11.TraceJoin.Controls
