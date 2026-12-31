import ComposeFeed
import Surface.Json
import Lean.Elab.Command
import Lean.Util.CollectAxioms

namespace F0.V11.Compiled.ComposeFeed.Controls
open ComposeMap

set_option Elab.async false
set_option maxRecDepth 65536
set_option maxHeartbeats 8000000

open Lean in
run_cmd do
  for root in [``ProofData, ``Locations, ``Evidence, ``Reason,
      ``Report, ``Decision, ``failureReason, ``replay,
      ``innerScope, ``locate, ``describe, ``checkNormal,
      ``ComposeMap.size, ``checkCompose, ``replay_sound, ``locate_sound,
      ``checkNormal_sound, ``checkCompose_sound] do
    let axs ← collectAxioms root
    for ax in axs do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected dependency {ax} in {root}"
    logInfo m!"AXIOMS {root} {axs.toList}"

def fixture (file : String) (imports : List String := []) : IO Surface.Graph := do
  let json ← IO.FS.readFile (file ++ ".json")
  let g ← IO.ofExcept (Lean.Json.parse json >>= Surface.decodeGraph)
  unless g.entry == file && g.files.map (·.path) == (file :: imports) do
    throw (IO.userError s!"unexpected graph paths for {file} {g.files.map (·.path)}")
  for (m, err) in g.lowered do
    if let some why := err then throw (.userError s!"{file}::{m} lowering {why}")
  return g

def plain (n : Int) : V := .con 0 [.int n]
def cell (n : Int) : V := .con 0 [plain n, .int n]

def lim : Limits := ⟨1000000000, ⟨4, 8, 256, 1024, 131072, 8192⟩⟩

def expect (label : String) (ok : Bool) : IO Unit := do
  unless ok do throw (.userError ("FAIL " ++ label))
  IO.println ("PASS " ++ label)

def proposal (g : Surface.Graph) (m : String) : IO Evidence := do
  unless g.lowered.lookup m == some none do
    throw (.userError s!"{m} lowering {repr (g.lowered.lookup m)}")
  match propose g m lim with
  | .ok e => return e
  | .error why => throw (.userError s!"{m} search {repr why}")

def replayOn (g : Surface.Graph) (m : String) (e : Evidence) : IO (Option Locations × Report) := do
  match checkCompose g m (lim.reach.states + 1) e with
  | .ok (.direct r) => return (none, r)
  | .ok (.imported loc r) => return (some loc, r)
  | .error why => throw (.userError s!"{m} replay {repr why}")

def verdict (r : Report) (path : List V := []) : Bool :=
  match r.out with
  | .safe => path.isEmpty
  | .violation tr (.predicateFalse 0) => !path.isEmpty && decide (tr = path)
  | _ => false

def refused (g : Surface.Graph) (m : String) (e : Evidence) (reason : Reason) : Bool :=
  match checkCompose g m (lim.reach.states + 1) e with
  | .error why => decide (why = reason)
  | _ => false

def stopped (g : Surface.Graph) (m : String) (reason : Stop) (limits := lim) : Bool :=
  match ComposeFeed.run g m limits with
  | .error why => decide (why = reason)
  | _ => false

-- callback.spock:4-7,9-14. Toggle closes on 0,1. Jump breaks n < 2 at 2.
def callbacks : IO Unit := do
  let g ← fixture "callback.spock"
  let good ← proposal g "callback_ok"
  let (a, r) ← replayOn g "callback_ok" good
  expect "callback_ok direct safe" (a.isNone && verdict r)
  let bad ← proposal g "callback_bad"
  let (b, s) ← replayOn g "callback_bad" bad
  expect "callback_bad direct 0->2 slot 0" (b.isNone && verdict s [plain 2, plain 0])
  expect "missing successor closure" (refused g "callback_ok"
    { good with proof := .tree (.node .leaf (plain 0) .leaf) } .closure)
  expect "one state" (stopped g "callback_ok" (.reach .states)
    { lim with reach := { lim.reach with states := 1 } })
  expect "no graph work" (stopped g "callback_bad" .graph { lim with graph := 0 })

-- handler.spock:10,17,31,33,37-43. Double replaces Cell in entry zero.
def handlers : IO Unit := do
  let g ← fixture "handler.spock"
  let good ← proposal g "binding_ok"
  let (a, r) ← replayOn g "binding_ok" good
  expect "binding_ok direct Cell safe" (a.isNone && verdict r &&
    decide (r.bindings = [⟨"Counter", "Cell", 0⟩]))
  let bad ← proposal g "binding_bad"
  let (some loc, s) ← replayOn g "binding_bad" bad | throw (.userError "lost inherited locations")
  let file := "handler.spock"
  let parent := Import.Origin.entry file "binding_ok" 0
  expect "binding_bad imported Double 0->2 slot 0"
    (verdict s [cell 2, cell 0] && decide (s.bindings = [⟨"Counter", "Double", 0⟩]) &&
      decide (loc.origins = .entry file "binding_bad" 0 ::
        [1,2,3].map fun i => .entry file "binding_ok" i))
  expect "binding_bad metadata exhausts bytes" (stopped g "binding_bad" (.reach .bytes)
    { lim with reach := { lim.reach with bytes := 100 } })
  expect "changed binding origin locations" (refused g "binding_bad"
    { bad with locations := some { loc with origins := parent :: loc.origins.tail } } .locations)

-- controls/imports/shared.spock:15-25,29-41,53,56. Two effects share
-- Cell, but the handler places and the two counters must remain distinct.
def shared : IO Unit := do
  let g ← fixture "shared.spock"
  let e ← proposal g "both"
  let (some loc, r) ← replayOn g "both" e | throw (.userError "lost copies")
  expect "both safe with two Cell copies" (verdict r &&
    decide (r.bindings = [⟨"Up", "Cell as Up", 0⟩, ⟨"Down", "Cell as Down", 1⟩]) &&
    decide (loc.copies = [⟨"Up", "Cell", "Cell as Up"⟩, ⟨"Down", "Cell", "Cell as Down"⟩]))
  expect "budget covers source alone but not copies" (stopped g "both" .graph { lim with graph := 5000 })
  expect "missing copy locations" (refused g "both"
    { e with locations := some { loc with copies := loc.copies.tail } } .locations)

-- controls/imports/pipeline.spock:4,35-41,53-55,81-92 and stages.spock:3-9.
-- Clamping always keeps each reading at most ten and the sum at most thirty.
def files : IO Unit := do
  let g ← fixture "pipeline.spock" ["stages.spock"]
  let m := "calibrated_batch"
  let e ← proposal g m
  let (some loc, r) ← replayOn g m e | throw (.userError "lost import")
  expect "calibrated_batch safe with imported declarations" (verdict r &&
    loc.items.any (fun i => i.file == "stages.spock") &&
    loc.items.any (fun i => i.file == "pipeline.spock") &&
    decide (loc.origins = [0,1,2,3].map fun i => .entry "pipeline.spock" m i))
  expect "missing imported items locations" (refused g m
    { e with locations := some { loc with items := loc.items.filter (·.file == "pipeline.spock") } }
    .locations)

def decision (g : Surface.Graph) (m : String) : IO Decision := do
  match ComposeFeed.run g m lim with
  | .ok d => return d
  | .error why => throw (.userError s!"{g.entry}::{m} {repr why}")

-- combined.spock adds callback.spock:1 and an unused generic to
-- handler.spock. The predicate at 33 now goes through the callback.
def combined : IO Unit := do
  let g ← fixture "combined.spock"
  let .direct r ← decision g "binding_ok" | throw (.userError "expected direct Cell")
  expect "callback with Cell safe and idle generic" (verdict r &&
    r.idle == ["unused"] && decide (r.bindings = [⟨"Counter", "Cell", 0⟩]))
  let .imported _ s ← decision g "binding_bad" | throw (.userError "expected imported Double")
  expect "callback with Double 0->2 and idle generic" (verdict s [cell 2, cell 0] &&
    s.idle == ["unused"] && decide (s.bindings = [⟨"Counter", "Double", 0⟩]))

-- exceptions.spock:5-6. Both predicates are defined at zero. At
-- one the divisor vanishes or the evaluator's subset limit is hit.
def refusals : IO Unit := do
  let g ← fixture "exceptions.spock"
  expect "division by zero fault" (stopped g "faults" (.reach .fault))
  expect "subset limit gap" (stopped g "gaps" (.reach .gap))
  let mixed ← fixture "mixed.spock"
  expect "fair request alongside finite request" (stopped mixed "mixed" .fair)

  expect "model fairness" (stopped g "fair" .fair)
  expect "false edge has no ComposeMap evidence" (stopped mixed "false_edge" .unsupportedEdge)
  -- Replay the very same generated tree with a finite and a mixed request.
  let e ← proposal mixed "toggle"
  let (_, r) ← replayOn mixed "finite_flip" e
  expect "finite request closes on toggle tree" (verdict r &&
    decide (r.standings = [(⟨3, 0⟩, .selected)]))
  expect "same tree with fair request unsupported" (refused mixed "mixed" e .unsupported)

end F0.V11.Compiled.ComposeFeed.Controls

open F0.V11.Compiled.ComposeFeed.Controls in
def main : IO Unit := do
  let mut failed := false
  for test in [callbacks, handlers, shared, files, combined, refusals] do
    try test catch e =>
      failed := true
      IO.eprintln (toString e)
  if failed then throw (.userError "composition controls failed")
