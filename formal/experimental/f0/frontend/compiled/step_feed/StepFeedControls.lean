import StepFeed
import ReachControls
import Lean.Elab.Command
import Lean.Util.CollectAxioms

namespace F0.V11.Compiled.FeedChecks
open ReachChecks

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

def proposal (g : Surface.Graph) (m : String) : IO (Listing × StepEvidence) := do
  match feedStep g m limits with
  | .error e => throw (IO.userError s!"{m} unexpected stop {repr e}")
  | .ok e => return e

def stopped (g : Surface.Graph) (m : String) (lim : ReachLimits) (want : FeedStop) : IO Unit := do
  let .error got := runStepFeed g m lim | throw (IO.userError s!"{m} reached checker")
  unless got = want do throw (IO.userError s!"{m} expected {repr want}, got {repr got}")
  IO.println s!"PASS {m} expected={repr want} observed={repr got}"

/-- Exact states, including reply and both empty notification queues.
Resident's value stays 1 as its weight changes from 2 to 1. -/
def cache (entries : List V) (weight : Int) (reply : Nat) : V :=
  .con 0 [.list entries, .int entries.length, .int weight, .con reply [], .list [], .list []]

def safeRows (g : Surface.Graph) (m rule : String) (states edges : Nat) : IO Unit := do
  let (rules, e) ← proposal g m
  let .tree t rows := e | throw (.userError s!"{m} expected a tree")
  let count := rows.foldl (fun n row => n + row.length) 0
  unless t.count == states && rows.length == states && count == edges do
    throw (.userError s!"{m} expected {states}/{edges}, got {t.count}/{count}")
  expect g m s!"states={states} edges={edges}" rules e (.accepted .Full ⟨2, [rule]⟩ .safe)

def bounded (g : Surface.Graph) (m : String) : IO Unit := do
  unless g.lowered.lookup m == some none do throw (.userError s!"{m} lowering {repr (g.lowered.lookup m)}")
  match runStepFeed g m limits with
  | .error (.reach .fanout) => IO.println s!"PASS {m} fanout before empty tail"
  | .error why => throw (.userError s!"{m} expected fanout, got {repr why}")
  | .ok d => throw (.userError s!"{m} expected fanout, reached checker: {describe d}")

-- Run all cases, so one refusal cannot hide a different regression.
def runAll (checks : List (IO Unit)) : IO Unit := do
  let mut failed := false
  for check in checks do
    try check catch err =>
      IO.println s!"FAIL {err}"
      failed := true
  if failed then throw (.userError "bounded expansion regressions")

def controls : IO Unit := do
  let a ← fixture "choices.spock"
  let b ← fixture "waiting.spock"
  runAll [bounded a "m", bounded a "nested", bounded a "diagnostic",
    safeRows a "bounded" "unit" 2 2, safeRows b "drain" "shrinks" 4 4,
    safeRows b "empty" "shrinks" 1 0]
  IO.println s!"reach starts={limits.starts} fanout={limits.fanout} states={limits.states} steps={limits.steps} bytes={limits.bytes} fuel={limits.fuel}"
  let g ← fixture "pilot.spock"
  let l : Listing := ⟨2, ["unit"]⟩
  let (rules, tree) ← proposal g "step"
  expect g "step" "toggle" rules tree (.accepted .Full l .safe)
  let .tree t [first, back] := tree | throw (IO.userError "two rows required")
  unless back = values [0] do throw (IO.userError "missing return")
  expect g "step" "drop-return" rules (.tree t [first, []]) (.refused .successors)
  let (rules, edge) ← proposal g "skip"
  expect g "skip" "jump" rules edge (.accepted .Full l (.stepViolation (values [2, 0]) (.stepPropertyFalse 0)))
  let .edge tr 0 := edge | throw (IO.userError "expected edge at slot 0")
  expect g "skip" "wrong-slot" rules (.edge tr 1) (.refused .stepFailure)
  stopped g "step" { limits with steps := 1 } (.reach .steps)
  -- Four header bytes, twelve for discovery, six for the row, then
  -- seven for slot, trace length and the failing target.
  stopped g "skip" { limits with bytes := 28 } (.reach .bytes)
  let .ok got := runStepFeed g "skip" { limits with bytes := 29 } | throw (IO.userError "exact trace cap")
  let want := StepDecision.accepted .Full l (.stepViolation (values [2, 0]) (.stepPropertyFalse 0))
  unless same got want do throw (IO.userError s!"expected {describe want}, got {describe got}")
  IO.println s!"PASS skip bytes=29 expected {describe want}, actual {describe got}"
  ReachChecks.controls g
  let fan ← fixture "step_props.spock"
  let viaOne := values [4, 1, 0]
  let viaTwo := values [4, 2, 0]
  let viaThree := values [4, 3, 0]
  let (rules, e) ← proposal fan "ordered"
  let ordered : Listing := ⟨3, ["rises", "not_from_two", "never_four"]⟩
  -- BFS takes 1 → 4 before 2 → 4. The first false slot depends on that edge.
  expect fan "ordered" "first-edge" rules e
    (.accepted .Full ordered (.stepViolation viaOne (.stepPropertyFalse 2)))
  expect fan "ordered" "first-false" rules (.edge viaTwo 1)
    (.accepted .Full ordered (.stepViolation viaTwo (.stepPropertyFalse 1)))
  expect fan "ordered" "later-false" rules (.edge viaTwo 2) (.refused .stepFailure)
  let (rules, e) ← proposal fan "shared"
  expect fan "shared" "new-parent" rules e
    (.accepted .Full ⟨3, ["not_from_two"]⟩ (.stepViolation viaTwo (.stepPropertyFalse 0)))
  let (rules, e) ← proposal fan "bad_state"
  let noFour : Listing := ⟨3, ["never_four"]⟩
  expect fan "bad_state" "state-before-edge" rules e (.accepted .Full noFour (.violation viaOne (.predicateFalse 0)))
  expect fan "bad_state" "edge-instead" rules (.edge viaOne 0) (.refused .unsettled)
  expect fan "bad_state" "state-slot" rules (.state viaOne 1) (.refused .stateFailure)
  stopped fan "fault_first" limits (.reach (.stepFault 0))
  stopped fan "faulting" limits (.reach (.stepFault 0))
  expect fan "faulting" "fault-is-not-false" ⟨3, ["faults_from_three"]⟩
    (.edge viaThree 0) (.refused .stepFault)
  stopped fan "too_many" limits (.reach .gap)
  stopped fan "empty" limits .noRules
  stopped fan "free" limits .noRules
  stopped fan "outside" limits (.reach .filters)
  stopped fan "outside_step" limits (.reach .filters)
  stopped fan "climbs" { limits with fanout := 2 } (.reach .fanout)
  let (rules, tree) ← proposal fan "still"
  expect fan "still" "stutter" rules tree (.accepted .Full ⟨3, ["moves", "faults_on_a_stutter"]⟩ .safe)
  let b ← fixture "branches.spock"
  let (rules, tree) ← proposal b "twice"
  expect b "twice" "duplicates" rules tree (.accepted .Full l .safe)
  let .tree t [row, lastRow] := tree | throw (IO.userError "missing rows")
  unless row = values [1, 1] ∧ lastRow = values [0, 0] do throw (IO.userError "lost duplicates")
  expect b "twice" "remove-repeat" rules (.tree t [row, lastRow.tail]) (.refused .successors)
  let (rules, e) ← proposal b "back"
  expect b "back" "edge-to-seen" rules e
    (.accepted .Full ⟨2, ["rises"]⟩ (.stepViolation (values [0, 1, 0]) (.stepPropertyFalse 0)))
  stopped b "twice" { limits with steps := 3 } (.reach .steps)
  stopped b "two_starts" { limits with starts := 1 } (.reach .starts)
  stopped b "two_starts" { limits with states := 1 } (.reach .states)
  safeRows b "dynamic" "unit" 1 1
  stopped b "extra" limits (.reach .refinements)
  stopped b "unbounded" { limits with states := 3 } (.reach .states)
  let (rules, e) ← proposal fan "false_first"
  expect fan "false_first" "false before fault" rules e
    (.accepted .Full ⟨3, ["not_from_three", "faults_from_three"]⟩
      (.stepViolation viaThree (.stepPropertyFalse 0)))
  -- Admission.valid requires distinct names, even though Rust lowers both.
  unless b.lowered.lookup "duplicate" == some none do throw (.userError "duplicate lowering")
  let .error why := prepare b "duplicate" | throw (.userError "admitted duplicate")
  unless why == "invalid or unsupported: step_properties" do throw (.userError why)
  stopped b "duplicate" limits .program
  let waiting ← fixture "waiting.spock"
  runAll [
    stopped b "no_start" limits (.reach .noStart),
    stopped b "init_fault" limits (.reach .fault),
    stopped b "stuck" limits (.reach .deadlock),
    safeRows b "finished" "unit" 1 0,
    stopped b "end_fault" limits (.reach .fault),
    stopped b "state_fault" limits (.reach .fault),
    stopped b "action_fault" limits (.reach .fault),
    stopped b "fault_priority" limits (.reach .fault),
    stopped b "gap_priority" limits (.reach .gap),
    stopped b "omitted" { limits with fuel := 0 } .projection,
    safeRows b "dispatched" "unit" 2 2,
    safeRows b "via_bind" "unit" 2 2,
    stopped b "via_bind" { limits with steps := 3 } (.reach .steps),
    stopped waiting "drain" { limits with fanout := 1 } (.reach .fanout)]
  let g ← fixture "write_options.spock"
  let resident := fun w => V.con 0 [.con 0 [], .int 1, .int w]
  let peer := V.con 0 [.con 1 [], .int 1, .int 2]
  let tr := [cache [peer, resident 1] 3 1, cache [resident 1] 1 1,
    cache [resident 2] 2 1, cache [] 0 0]
  let (rules, e) ← proposal g "seek_equal"
  let l : Listing := ⟨4, ["no_pair_after_equal"]⟩
  expect g "seek_equal" "projected" rules e
    (.accepted (.Projected ("expect", 5) []) l (.stepViolation tr (.stepPropertyFalse 0)))

-- Two processes so peak RSS is reported independently. Check consumes
-- the same typed fixture that search must match in full, including tree
-- shape, raw row order and wraparound. No search runs in the check process.
private def cover : Nat → Nat → Nat → Tree
  | 0, _, _ => .leaf
  | d + 1, lo, hi =>
    if lo ≥ hi then .leaf else
    let mid := (lo + hi) / 2
    .node (cover d lo mid) (state mid) (cover d (mid + 1) hi)

private def sameCover : Tree → Tree → Bool
  | .leaf, .leaf => true
  | .node l v r, .node a w b => v.same w && sameCover l a && sameCover r b
  | _, _ => false

private def ten (i : Nat) : List V :=
  (List.range 10).map fun j => state ((i + j + 1) % 10000 : Nat)

def measure (phase : String) : IO Unit := do
  let g ← fixture "branches.spock"
  let m := "measured"
  unless g.lowered.lookup m == some none do throw (.userError "measurement lowering")
  let big : ReachLimits := ⟨1, 10, 10000, 100000, 4000000, 2000000⟩
  let rules : Listing := ⟨2, ["in_range"]⟩
  let elapsed ← match phase with
    | "search" => do
      let start ← IO.monoMsNow
      let .ok (label, .tree t rows) := feedStep g m big
        | throw (.userError "expected closed search")
      let stop ← IO.monoMsNow
      unless label = rules ∧ rows.length = 10000 ∧ sameCover t (cover 20 0 10000) = true do
        throw (.userError "wrong listing or tree")
      for row in rows, i in [:10000] do
        unless row = ten i do throw (.userError s!"wrong successors at {i}")
      pure (stop - start)
    | "check" => do
      let e := StepEvidence.tree (cover 20 0 10000) ((List.range 10000).map ten)
      let start ← IO.monoMsNow
      let got := checkStep g m big.states rules e
      let stop ← IO.monoMsNow
      unless same got (.accepted .Full rules .safe) do throw (.userError (describe got))
      pure (stop - start)
    | _ => throw (.userError "expected search or check")
  IO.println s!"BENCH {phase} states=10000 edges=100000 elapsed_ms={elapsed}"

end F0.V11.Compiled.FeedChecks

open F0.V11.Compiled.FeedChecks in
def main : List String → IO Unit
  | [] => controls
  | [phase] => measure phase
  | _ => throw (.userError "unexpected arguments")
