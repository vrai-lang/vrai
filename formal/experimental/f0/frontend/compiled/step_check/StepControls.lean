import CheckStep
import Surface.Json
import Lean.Elab.Command
import Lean.Util.CollectAxioms

namespace F0.V11.Compiled.StepChecks

set_option Elab.async false
set_option maxRecDepth 65536
set_option maxHeartbeats 8000000

open Lean in
run_cmd do
  for root in [``StepEvidence, ``StepError, ``StepDecision, ``successorRows, ``edgeError,
      ``replayStep, ``replayStep_sound, ``stepScope, ``stepScope_sound, ``evidenceSize, ``checkStep,
      ``checkStep_sound, ``checkStep_exclusive] do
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

def values (ns : List Int) : List V := ns.map state

def showState : V → String
  | .con 0 [.int n] => toString n
  | .con 0 [_, .int n, .int w, _, _, _] => s!"count={n}/weight={w}"
  | _ => "other"

def sameOutcome : StepStatementV11.Outcome → StepStatementV11.Outcome → Bool
  | .safe, .safe => true
  | .violation xs f, .violation ys h => decide (xs = ys ∧ f = h)
  | .stepViolation xs f, .stepViolation ys h => decide (xs = ys ∧ f = h)
  | _, _ => false

def same : StepDecision → StepDecision → Bool
  | .refused a, .refused b => decide (a = b)
  | .accepted a l x, .accepted b k y =>
    decide (a.omitted = b.omitted ∧ l = k) && sameOutcome x y
  | _, _ => false

def describe : StepDecision → String
  | .refused why => s!"refused {repr why}"
  | .accepted sc l x =>
    let label := s!"omit {repr sc.omitted} steps@{l.position} {l.names}"
    match x with
    | .safe => label ++ " safe"
    | .violation tr (.predicateFalse i) => s!"{label} state {i} reversed {tr.map showState}"
    | .stepViolation tr (.stepPropertyFalse i) => s!"{label} edge {i} reversed {tr.map showState}"
    | _ => "unexpected failure"

def expect (g : Surface.Graph) (m test : String) (label : Listing) (e : StepEvidence)
    (want : StepDecision) (limit : Nat := 5) : IO Unit := do
  unless g.lowered.lookup m == some none do throw (IO.userError s!"lowering failed for {m}")
  let got := checkStep g m limit label e
  let detail := s!"{g.entry}::{m} {test} limit={limit} expected {describe want}, actual {describe got}"
  unless same got want do throw (IO.userError s!"FAIL {detail}")
  IO.println s!"PASS {detail}"

def one (n : Int) : Tree := .node .leaf (state n) .leaf
def cycleTree : Tree := .node (one 0) (state 1) .leaf
def cycleCover : StepEvidence := .tree cycleTree [values [1], values [0]]

def pilot : IO Unit := do
  let g ← fixture "pilot.spock"
  let l : Listing := ⟨2, ["unit"]⟩
  let jump := values [2, 0]
  expect g "step" "toggle" l cycleCover (.accepted .Full l .safe) 2
  expect g "step" "one short" l cycleCover (.refused .limit) 1
  expect g "step" "start absent" l (.tree (one 1) [values [0]]) (.refused .initialCoverage)
  expect g "step" "missing continuation" l (.tree (one 0) [values [1]]) (.refused .closure)
  expect g "step" "lost return to 0" l (.tree cycleTree [values [1], []]) (.refused .successors)
  expect g "step" "stale position" ⟨3, ["unit"]⟩ cycleCover (.refused .staleListing)
  expect g "step" "wrong method" ⟨2, ["other"]⟩ cycleCover (.refused .staleListing)
  expect g "skip" "jump" l (.edge jump 0)
    (.accepted .Full l (.stepViolation jump (.stepPropertyFalse 0))) 2
  expect g "skip" "short trace budget" l (.edge jump 0) (.refused .limit) 1
  expect g "skip" "wrong kind" l (.state jump 0) (.refused .stateFailure)
  expect g "skip" "wrong slot" l (.edge jump 1) (.refused .stepFailure)
  expect g "skip" "changed endpoint" l (.edge (values [1, 0]) 0) (.refused .endpoint)
  expect g "skip" "prior failing jump" l (.edge (values [0, 2, 0]) 0) (.refused .priorStep)

def back : IO Unit := do
  let g ← fixture "back.spock"
  let l : Listing := ⟨2, ["up"]⟩
  let .ok s := readS g "back" | throw (IO.userError "back program")
  unless clean s.context.base cycleTree cycleTree && cycleTree.has (state 0) &&
      decide (legal.steps s.context.base (state 0) = values [1]) &&
      decide (legal.steps s.context.base (state 1) = values [0]) &&
      s.heldAt (state 0) && !s.heldAt (state 1) do
    throw (IO.userError "expected a clean cycle failing only on 1 → 0")
  let tr := values [0, 1, 0]
  expect g "back" "only failure returns to initial" l cycleCover (.refused .unheld)
  expect g "back" "hide failing return" l (.tree cycleTree [values [1], []]) (.refused .successors)
  expect g "back" "return witness" l (.edge tr 0)
    (.accepted .Full l (.stepViolation tr (.stepPropertyFalse 0)))
  expect g "extra" "expect and inductive" l (.edge tr 0) (.refused .projection)
  expect g "omit" "projected safety" ⟨2, ["toggle"]⟩ cycleCover (.refused .projection)
  let bad := values [1, 0]
  let rules : Listing := ⟨2, ["toggle"]⟩
  expect g "state_bad" "state under omission" rules (.state bad 0)
    (.accepted (.Projected ("expect", 4) []) rules (.violation bad (.predicateFalse 0)))

def fan : IO Unit := do
  let g ← fixture "step_props.spock"
  let tree := Tree.node cycleTree (state 2) (.node (one 3) (state 4) .leaf)
  let cover := StepEvidence.tree tree ([values [1, 2, 3]] ++ List.replicate 4 (values [4]))
  let ordered : Listing := ⟨3, ["rises", "not_from_two", "never_four"]⟩
  let viaTwo := values [4, 2, 0]
  expect g "ordered" "first failed method" ordered (.edge viaTwo 1)
    (.accepted .Full ordered (.stepViolation viaTwo (.stepPropertyFalse 1)))
  expect g "ordered" "also false but later" ordered (.edge viaTwo 2) (.refused .stepFailure)
  expect g "ordered" "reordered" ⟨3, ["rises", "never_four", "not_from_two"]⟩
    (.edge viaTwo 1) (.refused .staleListing)
  let l : Listing := ⟨3, ["never_four"]⟩
  let viaOne := values [4, 1, 0]
  expect g "bad_state" "state first" l (.state viaOne 0)
    (.accepted .Full l (.violation viaOne (.predicateFalse 0)))
  expect g "bad_state" "false edge after bad target" l (.edge viaOne 0) (.refused .unsettled)
  expect g "outside" "filtered" l (.edge viaOne 0) (.refused .filters)
  expect g "empty" "empty list" ⟨3, []⟩ cover (.refused .noRules)
  expect g "free" "no setting" l cover (.refused .noRules)
  let fault : Listing := ⟨3, ["faults_from_three"]⟩
  expect g "faulting" "fault as false" fault (.edge (values [4, 3, 0]) 0) (.refused .stepFault)
  expect g "faulting" "fault in cover" fault cover (.refused .unheld)
  let gap : Listing := ⟨3, ["many"]⟩
  expect g "too_many" "gap as false" gap (.edge (values [1, 0]) 0) (.refused .stepGap)
  expect g "too_many" "gap in cover" gap cover (.refused .unheld)

/-- Exact states, including reply and both empty notification queues.
Resident's value stays 1 as its weight changes from 2 to 1. -/
def cache (entries : List V) (weight : Int) (reply : Nat) : V :=
  .con 0 [.list entries, .int entries.length, .int weight, .con reply [], .list [], .list []]

def writes : IO Unit := do
  let g ← fixture "write_options.spock"
  let resident := fun w => V.con 0 [.con 0 [], .int 1, .int w]
  let peer := V.con 0 [.con 1 [], .int 1, .int 2]
  let tr := [cache [peer, resident 1] 3 1, cache [resident 1] 1 1,
    cache [resident 2] 2 1, cache [] 0 0]
  let l : Listing := ⟨4, ["no_pair_after_equal"]⟩
  expect g "seek_equal" "equal write" l (.edge tr 0)
    (.accepted (.Projected ("expect", 5) []) l (.stepViolation tr (.stepPropertyFalse 0)))
  expect g "seek_equal" "wrong position" ⟨5, l.names⟩ (.edge tr 0) (.refused .staleListing)
  expect g "seek_equal" "state slot" l (.state tr 0) (.refused .stateFailure)
  expect g "seek_changed" "different duty" ⟨4, ["no_pair_after_changed"]⟩
    (.edge tr 0) (.refused .stepFailure)

end F0.V11.Compiled.StepChecks

open F0.V11.Compiled.StepChecks in
def main : IO Unit := do
  pilot
  back
  fan
  writes
