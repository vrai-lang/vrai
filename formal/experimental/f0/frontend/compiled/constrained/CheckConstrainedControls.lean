import CheckConstrained
import Surface.Json
import Lean.Elab.Command
import Lean.Util.CollectAxioms

namespace F0.V11.Compiled.ConstrainedControls

set_option Elab.async false
set_option maxRecDepth 65536
set_option maxHeartbeats 8000000

open Lean in
run_cmd do
  for root in [``labelsOf, ``sourceFilters, ``coverError, ``replayUnder, ``checkConstrained,
      ``replayUnder_sound, ``checkConstrained_sound, ``checkConstrained_exclusive] do
    let axs ← collectAxioms root
    for ax in axs do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected dependency {ax} in {root}"
    logInfo m!"AXIOMS {root} {axs.toList}"

def fixture (file : String) : IO Surface.Graph := do
  let json ← IO.FS.readFile (file ++ ".json")
  let g ← IO.ofExcept (Lean.Json.parse json >>= Surface.decodeGraph)
  unless g.entry == file && g.files.map (·.path) == [file] do
    throw (IO.userError s!"unexpected graph paths for {file}")
  return g

def state (n : Int) : V := .con 0 [.int n]
def one (n : Int) : Tree := .node .leaf (state n) .leaf
def pair01 : Tree := .node (one 0) (state 1) .leaf
def three : Tree := .node (one 0) (state 1) (one 2)
def counter (ns : List Int) : Evidence := .trail (ns.map state) (.predicateFalse 0)

def showState : V → String
  | .con 0 [.int n] => toString n
  | _ => "unexpected state"

def nodes : Tree → List String
  | .leaf => []
  | .node l v r => nodes l ++ [showState v] ++ nodes r

def describe : ConstrainedDecision → String
  | .refused why => s!"refused {repr why}"
  | .underFilters ks .safe => s!"full under {repr ks} safe"
  | .underFilters ks (.violation tr (.predicateFalse n)) =>
    s!"full under {repr ks} violation false({n}) reversed {tr.map showState}"
  | .underFilters _ (.violation ..) => "unexpected diagnosis"

def same : ConstrainedDecision → ConstrainedDecision → Bool
  | .refused a, .refused b => decide (a = b)
  | .underFilters a .safe, .underFilters b .safe => decide (a = b)
  | .underFilters a (.violation xs f), .underFilters b (.violation ys h) =>
    decide (a = b ∧ xs = ys ∧ f = h)
  | _, _ => false

def expect (g : Surface.Graph) (m : String) (labels : FilterLabels) (e : Evidence)
    (want : ConstrainedDecision) : IO Unit := do
  unless g.lowered.lookup m == some none do throw (IO.userError s!"lowering failed for {m}")
  let input := match e with
    | .tree t => s!"cover {nodes t}"
    | .trail tr (.predicateFalse i) => s!"reversed {tr.map showState} false({i})"
    | .trail .. => "other trail"
  let got := checkConstrained g m labels e
  let detail := s!"{g.entry}::{m} {repr labels} {input} expected {describe want}, actual {describe got}"
  unless same got want do throw (IO.userError s!"FAIL {detail}")
  IO.println s!"PASS {detail}"

def cuts : IO Unit := do
  let g ← fixture "cuts.spock"
  let narrow : Evidence := .tree (one 0)
  let bad := counter [2, 1, 0]
  let violation := SourceStatementV11.Outcome.violation [state 2, state 1, state 0] (.predicateFalse 0)
  let atStart : FilterLabels := [(("constraints", 3), "at_start")]
  let inCycle : FilterLabels := [(("constraints", 3), "in_cycle")]
  let descending : FilterLabels := [(("step_constraints", 3), "descending")]
  let successor : FilterLabels := [(("step_constraints", 3), "successor")]
  expect g "state_cut_ok" atStart narrow (.underFilters [("constraints", 3)] .safe)
  expect g "state_cut_bad" inCycle bad (.underFilters [("constraints", 3)] violation)
  expect g "step_cut_ok" descending narrow (.underFilters [("step_constraints", 3)] .safe)
  expect g "step_cut_bad" successor bad (.underFilters [("step_constraints", 3)] violation)
  expect g "base" [] bad (.refused .plain)
  expect g "state_cut_ok" [] narrow (.refused .filterCount)
  expect g "state_cut_ok" descending narrow (.refused .filters)
  expect g "state_cut_bad" inCycle narrow (.refused .missingSuccessor)
  expect g "step_cut_bad" successor narrow (.refused .missingSuccessor)
  expect g "state_cut_ok" atStart bad (.refused .filteredTrail)
  expect g "step_cut_ok" descending bad (.refused .filteredTrail)
  expect g "state_cut_bad" inCycle (counter [0, 1, 2]) (.refused .trailStart)
  expect g "step_cut_bad" successor (counter [1, 2, 0]) (.refused .invalidTrail)

def boundaries : IO Unit := do
  let g ← fixture "constrained.spock"
  expect g "unsatisfiable" [(("constraints", 2), "never")] (.tree (one 0))
    (.refused .noAdmittedStart)
  expect g "hidden_successor" [(("constraints", 2), "small")] (.tree (one 0))
    (.refused .excludedFailure)
  expect g "hidden_successor" [(("constraints", 2), "small")] (counter [9, 0])
    (.refused .filteredTrail)
  -- Separate constraint.edge pair. The beyond failure at 3 is outside.
  let pilot ← fixture "pilot.spock"
  expect pilot "boundary" [(("constraints", 2), "low")] (.tree pair01)
    (.underFilters [("constraints", 2)] .safe)
  expect pilot "beyond" [(("constraints", 2), "wider")] (.tree three)
    (.refused .excludedFailure)
  expect pilot "beyond" [(("constraints", 2), "wider")] (counter [3, 2, 1, 0])
    (.refused .filteredTrail)

def incoming : IO Unit := do
  -- Fan reduced to two incoming edges. With both filters, the state cut
  -- excludes 4 before the step predicate is called. Keep source order.
  let g ← fixture "fan.spock"
  let a := (("step_constraints", 0), "rises")
  let b := (("step_constraints", 0), "faults_from_three")
  let d := (("constraints", 4), "below_four")
  let inside : Evidence := .tree (.node (one 0) (state 1) (one 3))
  expect g "both_turned" [a, b, d] inside
    (.underFilters [("step_constraints", 0), ("step_constraints", 0), ("constraints", 4)] .safe)
  expect g "both_turned" [a, d] inside (.refused .filterCount)
  expect g "both_turned" [d, a, b] inside (.refused .filters)
  expect g "both_turned" [b, a, d] inside (.refused .filters)
  let all : Tree := .node pair01 (state 3) (one 4)
  expect g "rising" [(("step_constraints", 3), "rises")] (.tree all)
    (.underFilters [("step_constraints", 3)] .safe)
  let .ok c := readC g "faulting" | throw (IO.userError "faulting program")
  unless all.has (state 4) && goodC c all (state 1) && !goodC c all (state 3) &&
      decide (legal.steps c.base (state 1) = [state 4]) &&
      decide (legal.steps c.base (state 3) = [state 4]) &&
      c.lets (some (state 1)) (state 4) == .ok true &&
      c.lets (some (state 3)) (state 4) == .fault do
    throw (IO.userError "expected admitted 1 → 4 and fault on 3 → 4 with 4 in cover")
  IO.println "4 in cover, 1 → 4 admitted, 3 → 4 fault"
  expect g "faulting" [(("step_constraints", 3), "faults_from_three")] (.tree all)
    (.refused .filterFault)

end F0.V11.Compiled.ConstrainedControls

open F0.V11.Compiled.ConstrainedControls in
def main : IO Unit := do
  cuts
  boundaries
  incoming
