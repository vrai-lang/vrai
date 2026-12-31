import Route
import Surface.Json
import Lean.Elab.Command
import Lean.Util.CollectAxioms

namespace F0.V11.Compiled.Routing.Controls

set_option Elab.async false
set_option maxRecDepth 65536
set_option maxHeartbeats 8000000

open Lean in
run_cmd do
  for root in [``Family, ``Problem, ``Selection, ``Rejection, ``Shape, ``classify,
      ``classify_sound, ``admissionError, ``inspectPlan, ``route, ``Exact, ``inspectPlan_sound,
      ``exact_unique, ``route_sound, ``route_reserved] do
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

abbrev Labels := List (String × Nat × String)

inductive Expected where
  | v1 (duties : List Duty)
  | v2 (duties : List Duty) (filters : Labels)
  | reserved (duties : List Duty) (pos : Nat) (names : List String)
  | refused (why : Problem)
  deriving DecidableEq

def duty : Duty → String
  | .step => "step"
  | .range => "range"
  | .invariant i => s!"invariant({i})"
  | .terminal i => s!"terminal({i})"
  | .deadlock => "deadlock"

def showResult : Expected → String
  | .v1 ds => s!"v1 {ds.map duty}"
  | .v2 ds fs => s!"v2 {ds.map duty} {repr fs}"
  | .reserved ds pos names => s!"refused reserved {ds.map duty} step_properties@{pos} {names}"
  | .refused why => s!"refused {repr why}"

def observed : Except Rejection Selection → IO Expected
  | .ok x => do
    unless x.steps.setting.isNone && x.plan.view.metadata.excluded.isEmpty &&
        x.plan.pending.isEmpty do throw (IO.userError "live route with uncovered duties")
    let labels := x.filters.map fun f => (f.kind.key, f.position, f.name)
    match x.family with
    | .plainV1 =>
      unless labels.isEmpty do throw (IO.userError "plain route lost a filter")
      return .v1 x.duties
    | .filtersV2 => return .v2 x.duties labels
    | .reservedSteps => throw (IO.userError "reserved route enabled")
  | .error (.reserved x) => do
    let some l := x.steps.setting | throw (IO.userError "missing step listing")
    unless x.family == .reservedSteps && x.filters.isEmpty && x.plan.pending.isEmpty &&
        decide (SourceDraft.omitted x.plan = [("step_properties", l.position)]) &&
        decide (x.steps.properties.map (·.name) = l.names) &&
        decide (x.steps.properties.map (·.slot) = List.range l.names.length) do
      throw (IO.userError "wrong reservation")
    return .reserved x.duties l.position l.names
  | .error (.unsupported why) => pure (.refused why)

def expect (g : Surface.Graph) (m : String) (want : Expected) : IO Unit := do
  let got ← observed (route g m)
  let detail := s!"{g.entry}::{m} expected {showResult want}, actual {showResult got}"
  unless got = want do throw (IO.userError s!"FAIL {detail}")
  IO.println s!"PASS {detail}"

def inv : List Duty := [.step, .invariant 0, .deadlock]
def basic : List Duty := [.step, .deadlock]

def checkpoint : IO Unit := do
  let cuts ← fixture "cuts.spock"
  let pilot ← fixture "pilot.spock"
  expect cuts "base" (.v1 inv)
  expect cuts "step_cut_ok" (.v2 inv [("step_constraints", 3, "descending")])
  expect pilot "step" (.reserved basic 2 ["unit"])
  let v ← fixture "variants.spock"
  expect v "empty_filter" (.refused (.emptyListing "constraints"))
  expect v "empty_edge" (.refused (.emptyListing "step_constraints"))
  expect v "empty_steps" (.refused (.emptyListing "step_properties"))
  expect v "mixed" (.refused .mixed)
  expect v "mixed_edge" (.refused .mixed)
  expect v "filtered_expect" (.refused (.omittedSettings [("expect", 4)]))
  expect v "filtered_property" (.refused (.omittedSettings [("properties", 4)]))
  expect v "steps_expect" (.refused (.omittedSettings [("step_properties", 2), ("expect", 3)]))
  expect v "steps_property" (.refused (.omittedSettings [("step_properties", 2), ("properties", 3)]))
  IO.println "CHECKPOINT plain, filters, reserved and exclusion cases passed"

def boundaries : IO Unit := do
  let v ← fixture "variants.spock"
  expect v "unknown_key" (.refused .unknownSetting)
  expect v "absent_model" (.refused .unknownModel)
  expect v "only_expect" (.refused (.omittedSettings [("expect", 3)]))
  let p ← fixture "refinement.spock"
  expect p "follows_ok" (.refused .pending)
  expect p "follows_bad" (.refused .pending)
  -- This separate generic example fails linking before any requests can be read.
  let generic ← fixture "plain.spock"
  expect generic "grows" (.refused (.invalid "modules: unresolved name T"))
  expect v "changed" (.v2 inv
    [("constraints", 2, "wider"), ("constraints", 2, "low"), ("constraints", 2, "wider")])
  expect v "pair" (.v2 inv [("step_constraints", 3, "unit"), ("constraints", 4, "low")])
  expect v "repeated" (.v1 [.step, .invariant 0, .invariant 1])
  let rules ← fixture "judgments.spock"
  expect rules "judged" (.reserved inv 3 ["rises", "never_four"])
  expect rules "swapped" (.reserved inv 3 ["never_four", "rises"])
  let fan ← fixture "stepped.spock"
  expect fan "both" (.v2 inv [
    ("constraints", 2, "small"), ("constraints", 2, "below_four"), ("constraints", 2, "small"),
    ("step_constraints", 4, "faults_from_three"), ("step_constraints", 4, "rises"),
    ("step_constraints", 4, "rises")])
  expect fan "both_turned" (.v2 inv [("step_constraints", 0, "rises"),
    ("step_constraints", 0, "faults_from_three"), ("constraints", 4, "below_four")])
  let cuts ← fixture "cuts.spock"
  expect cuts "step_cut_bad" (.v2 inv [("step_constraints", 3, "successor")])
  expect cuts "state_cut_ok" (.v2 inv [("constraints", 3, "at_start")])
  expect cuts "state_cut_bad" (.v2 inv [("constraints", 3, "in_cycle")])
  let pilot ← fixture "pilot.spock"
  expect pilot "skip" (.reserved basic 2 ["unit"])

end F0.V11.Compiled.Routing.Controls

open F0.V11.Compiled.Routing.Controls in
def main : IO Unit := do
  checkpoint
  boundaries
