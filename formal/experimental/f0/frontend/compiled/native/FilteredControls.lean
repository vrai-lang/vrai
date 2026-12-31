import NativeMain
import Surface.Json
import Lean.Elab.Command
import Lean.Util.CollectAxioms

namespace F0.V11.Compiled.FilteredControls

set_option Elab.async false
set_option maxRecDepth 65536
set_option maxHeartbeats 8000000

open Lean in
run_cmd do
  for root in [``Routing.route_sound, ``checkBytes_sound,
      ``checkFilteredBytes, ``filteredResult_of_ok, ``checkFilteredBytes_sound] do
    let axs ← collectAxioms root
    for ax in axs do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected dependency {ax} in {root}"
    logInfo m!"AXIOMS {root} {axs.toList}"

def describe : Reason → String
  | .invalid why => "invalid " ++ why
  | .unsupported why => "unsupported " ++ why
  | .exhausted why => "exhausted " ++ why

-- Internal byte seam only. The wire controls supply canonical IDs and file hashes.
def fixture (file model : String) : IO (RequestBytes × Surface.Graph) := do
  let json ← IO.FS.readFile (file ++ ".json")
  let g ← IO.ofExcept (Lean.Json.parse json >>= Surface.decodeGraph)
  unless g.entry == file && g.files.map (·.path) == [file] && g.models.contains model do
    throw (IO.userError s!"wrong fixture {file}::{model}")
  let bytes ← IO.FS.readBinFile file
  let sha ← IO.FS.readFile (file ++ ".sha")
  return (⟨2, "fixture/" ++ model, file, [⟨file, bytes, sha.trimAscii.toString⟩],
    json.toUTF8, model, .plain, ⟨100, 100, 65536, 30000⟩⟩, g)

def rejected {α : Type} (label expected : String) (result : Except Reason α) : IO Unit := do
  let .error why := result | throw (IO.userError s!"accepted {label}")
  unless describe why == expected do
    throw (IO.userError s!"{label}: expected {expected}, got {describe why}")
  IO.println s!"PASS {label} refused {expected}"

def state (n : Int) : V := .con 0 [.int n]
def one (n : Int) : Tree := .node .leaf (state n) .leaf

def checked (r : RequestBytes) (g : Surface.Graph) (labels : FilterLabels) :
    IO (ByteArray × FilteredReply) := do
  let .ok plan := Routing.route g r.model | throw (IO.userError s!"route refused {r.model}")
  unless decide (plan.family = .filtersV2) do throw (IO.userError "wrong route")
  let bytes ← IO.ofExcept ((proposeFiltered r g).mapError describe)
  let o ← IO.ofExcept ((checkFilteredBytes r g bytes).mapError describe)
  unless o.schemaVersion == 2 && o.requestId == r.requestId && o.model == r.model &&
      decide (o.duties = [.step, .invariant 0, .deadlock]) &&
      decide (o.duties = plan.duties) && o.labels == labels &&
      o.positions == labels.map Prod.fst && labels == labelsOf plan.filters do
    throw (IO.userError s!"wrong binding or obligations {r.model}")
  IO.println s!"PASS {r.model} checked {repr o.labels}"
  return (bytes, o)

def cuts : IO Unit := do
  for (model, key, method, safe) in [
      ("state_cut_ok", "constraints", "at_start", true),
      ("state_cut_bad", "constraints", "in_cycle", false),
      ("step_cut_ok", "step_constraints", "descending", true),
      ("step_cut_bad", "step_constraints", "successor", false)] do
    let (r, g) ← fixture "cuts.spock" model
    let (bytes, o) ← checked r g [((key, 3), method)]
    if safe then
      let .safe 1 := o.verdict | throw (IO.userError s!"expected singleton {model}")
      IO.println s!"PASS {model} one checked state"
    else
      let .violation (.invariant 0) (.predicateFalse 0) tr := o.verdict
        | throw (IO.userError s!"expected failed invariant 0 for {model}")
      unless decide (tr = [state 0, state 1, state 2]) do throw (IO.userError "wrong witness")
      rejected "trail bound" "exhausted trail"
        (checkFilteredBytes {r with limits.maxSteps := 1} g bytes)
      rejected "search trail bound" "exhausted trail"
        (proposeFiltered {r with limits.maxSteps := 1} g)
      rejected "state bound" "exhausted states"
        (proposeFiltered {r with limits.maxStates := 1} g)
    rejected "wrong version" "unsupported version" (checkFilteredBytes {r with schemaVersion := 1} g bytes)
    rejected "foreign graph" "invalid graph identity" (checkFilteredBytes {r with entry := "other"} g bytes)
    rejected "trailing byte" "invalid proposal encoding" (checkFilteredBytes r g (bytes.push 0))
    rejected "truncated" "invalid proposal encoding" (checkFilteredBytes r g (bytes.extract 0 (bytes.size - 1)))
    let tiny := {r with limits.budget := bytes.size - 1}
    rejected "proposal budget" "exhausted proposal bytes" (checkFilteredBytes tiny g bytes)
    rejected "search budget" "exhausted proposal bytes" (proposeFiltered tiny g)
  let (empty, ge) ← fixture "empty_refinement.spock" "state_cut_ok"
  let (_, res) ← checked empty ge [(("constraints", 3), "at_start")]
  let .safe 1 := res.verdict | throw (IO.userError "empty refines changed the answer")
  IO.println "PASS empty refines adds zero refinements"
  let (r, g) ← fixture "cuts.spock" "base"
  let bytes ← IO.ofExcept ((encodeEvidence (.tree (one 0))).mapError describe)
  rejected "empty filters" "unsupported empty filters" (checkFilteredBytes r g bytes)

def incoming : IO Unit := do
  let (r, g) ← fixture "fan.spock" "both_turned"
  let a := (("step_constraints", 0), "rises")
  let b := (("step_constraints", 0), "faults_from_three")
  let d := (("constraints", 4), "below_four")
  let (bytes, o) ← checked r g [a, b, d]
  let .safe 3 := o.verdict | throw (IO.userError "expected three states")
  rejected "cover bound" "exhausted states"
    (checkFilteredBytes {r with limits.maxStates := 2} g bytes)
  let some e := decodeEvidence bytes | throw (IO.userError "missing cover")
  for forged in [[b, a, d], [d, a, b], [(("step_constraints", 1), "rises"), b, d]] do
    let .refused .filters := checkConstrained g r.model forged e
      | throw (IO.userError "method, order or position forgery survived")
  let .refused .filterCount := checkConstrained g r.model [a, d] e
    | throw (IO.userError "missing filter survived")
  let small := (("constraints", 2), "small")
  let below := (("constraints", 2), "below_four")
  let rises := (("step_constraints", 4), "rises")
  let faults := (("step_constraints", 4), "faults_from_three")
  let (both, gb) ← fixture "fan.spock" "both"
  let (_, dup) ← checked both gb [small, below, small, faults, rises, rises]
  let .safe 3 := dup.verdict | throw (IO.userError "duplicate count")
  let t := Tree.node (.node (one 0) (state 1) .leaf) (state 3) (one 4)
  let full ← IO.ofExcept ((encodeEvidence (.tree t)).mapError describe)
  let (fault, gf) ← fixture "fan.spock" "faulting"
  rejected "second incoming edge" "unsupported filter fault" (proposeFiltered fault gf)
  rejected "second incoming edge replay" "unsupported filter fault" (checkFilteredBytes fault gf full)
  IO.println "PASS forged order, position, same-slot swap, missing filter and duplicates"

def boundaries : IO Unit := do
  let bytes ← IO.ofExcept ((encodeEvidence (.tree (one 0))).mapError describe)
  for (name, reason) in [("hidden_successor", "excluded failure"),
      ("unsatisfiable", "no admitted start")] do
    let (r, g) ← fixture "constrained.spock" name
    rejected name ("unsupported " ++ reason) (proposeFiltered r g)
    rejected (name ++ " replay") ("unsupported " ++ reason) (checkFilteredBytes r g bytes)

-- Trail bytes store the last state first. Change one obligation at a
-- time, keeping a real graph and (except for the slot test) a named duty.
def trailControls : IO Unit := do
  let (r, g) ← fixture "cuts.spock" "state_cut_bad"
  let trail := [state 2, state 1, state 0]
  let invalid := fun why : CutError => "invalid " ++ reprStr why
  let refuse := fun (req : RequestBytes) (graph : Surface.Graph) (label why : String)
      (e : Evidence) => do
    let bytes ← IO.ofExcept ((encodeEvidence e).mapError describe)
    rejected label why (checkFilteredBytes req graph bytes)
  let bytes ← IO.ofExcept ((encodeEvidence (.trail trail (.predicateFalse 0))).mapError describe)
  let .ok _ := checkFilteredBytes r g bytes | throw (IO.userError "valid trail refused")
  refuse r g "forged start" (invalid .trailStart) (.trail [state 2, state 1] (.predicateFalse 0))
  refuse r g "forged edge" (invalid .invalidTrail) (.trail [state 2, state 0] (.predicateFalse 0))
  refuse r g "forged end" (invalid .invalidTrail) (.trail [state 1, state 0] (.predicateFalse 0))
  refuse r g "absent duty" "invalid failure slot" (.trail trail (.predicateFalse 1))
  let (two, gt) ← fixture "mixture.spock" "two"
  let .ok _ := checkFilteredBytes two gt bytes | throw (IO.userError "slot zero refused")
  refuse two gt "another invariant" (invalid .invalidTrail) (.trail trail (.predicateFalse 1))
  let (step, gs) ← fixture "cuts.spock" "step_cut_ok"
  refuse step gs "excluded edge" (invalid .filteredTrail) (.trail trail (.predicateFalse 0))
  let (hidden, gh) ← fixture "constrained.spock" "hidden_start"
  rejected "hidden start search" "unsupported excluded failure" (proposeFiltered hidden gh)
  refuse hidden gh "excluded start" (invalid .filteredTrail) (.trail [state 9] (.predicateFalse 0))
  refuse hidden gh "hidden failure in cover" (invalid .initialCoverage) (.tree (one 0))
  let (cut, gc) ← fixture "constrained.spock" "cut_off"
  let (_, safe) ← checked cut gc [(("constraints", 2), "small")]
  let .safe 3 := safe.verdict | throw (IO.userError "excluded successor is not deadlock")
  let (stop, gd) ← fixture "constrained.spock" "masked_deadlock"
  let (_, bad) ← checked stop gd [(("constraints", 2), "small")]
  let .violation .deadlock .deadlock path := bad.verdict
    | throw (IO.userError "missed deadlock")
  unless decide (path = trail.reverse) do throw (IO.userError "deadlock trace")
  IO.println "PASS cut off versus real deadlock"

def dispatchControls : IO Unit := do
  let run : RequestBytes → Surface.Graph → (ByteArray → ByteArray) → List String → String → IO Unit :=
    fun r g alter expected result => do
      let calls ← IO.mkRef ([] : List String)
      let record := fun s => calls.modify (s :: ·)
      let answer ← dispatchRequest r g record
        (fun req graph => (propose req graph).map alter)
        (fun req graph => (proposeFiltered req graph).map alter)
      let actual := match answer with
        | .plain _ => "plain"
        | .filtered _ => "filtered"
        | .refused why => describe why
      let log := (← calls.get).reverse
      unless log == expected && actual == result do
        throw (IO.userError s!"{r.model} expected {expected} {result}, got {log} {actual}")
      IO.println s!"PASS dispatch {r.model} {log} {actual}"
  let (base, g) ← fixture "cuts.spock" "base"
  let plain := { base with schemaVersion := 1 }
  let p := ["produce v1", "check v1"]
  let f := ["produce v2", "check v2"]
  run plain g id p "plain"
  run plain g (·.push 0) p "invalid proposal encoding"
  run base g id [] "invalid wrong schema version"
  let (r, graph) ← fixture "cuts.spock" "state_cut_bad"
  run r graph id f "filtered"
  run r graph (·.push 0) f "invalid proposal encoding"
  -- The singleton is valid for the narrow cut. The same bytes miss
  -- an admitted successor under the wide cut. No retry is permitted.
  let (narrow, gn) ← fixture "cuts.spock" "state_cut_ok"
  let old ← IO.ofExcept ((proposeFiltered narrow gn).mapError describe)
  run r graph (fun _ => old) f ("invalid " ++ reprStr CutError.missingSuccessor)
  run { r with limits.maxStates := 1 } graph id ["produce v2"] "exhausted states"
  run { r with schemaVersion := 1 } graph id [] "unsupported scope, filters or pending duties"
  let (mixed, gm) ← fixture "mixture.spock" "mixed"
  run mixed gm id [] "unsupported mixed duties"
  let (reserved, gs) ← fixture "mixture.spock" "steps"
  run reserved gs id [] "unsupported reserved step properties"

#eval show IO Unit from do
  cuts
  incoming
  boundaries
  trailControls
  dispatchControls

end F0.V11.Compiled.FilteredControls
