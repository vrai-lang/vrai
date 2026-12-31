import BehaviorCheck
import V11TemporalSearch
import Surface.Json
import Lean.Elab.Command
import Lean.Util.CollectAxioms

namespace F0.V11.Compiled.BehaviorChecks

set_option Elab.async false
set_option maxRecDepth 65536
set_option maxHeartbeats 8000000

open Lean in
run_cmd do
  for root in [``BehaviorEvidence, ``BehaviorError, ``BehaviorDecision, ``behaviorLists,
      ``behaviorOutcome, ``behaviorSize, ``selectionError, ``checkCoverB,
      ``checkCoverB_sound, ``viewError, ``checkViewsB, ``checkViewsB_sound,
      ``productError, ``lassoError, ``replayBehavior, ``replayBehavior_sound,
      ``checkBehavior, ``checkBehavior_sound] do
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

open BehaviorStatementV11 (Lists Outcome)

def same : BehaviorDecision → BehaviorDecision → Bool
  | .refused a, .refused b => decide (a = b)
  | .accepted a (.holds ps qs), .accepted b (.holds rs ss) =>
    decide (a = b ∧ ps = rs ∧ qs = ss)
  | .accepted a (.refuted k l), .accepted b (.refuted i r) =>
    decide (a = b ∧ k = i ∧ l = r)
  | _, _ => false

def showState : V → String
  | .con 0 [.int n] => toString n
  | _ => "?"

def clauseText (i : Instance) : String :=
  let strength := if i.strong then "strong" else "weak"
  let vs := i.values.map fun | .int n => toString n | _ => "?"
  s!"{i.at_.position}.{i.at_.index} {strength} {i.names}={vs}"

def describe : BehaviorDecision → String
  | .refused why => s!"refused {repr why}"
  | .accepted r out =>
    let info := s!"full instances={r.model.map clauseText} views={r.views.map (·.index)}"
    match out with
    | .holds [k] [] => s!"{info} holds {k.position}.{k.index}"
    | .refuted k l =>
      s!"{info} refuted {k.position}.{k.index} states={l.states.map showState} back={l.stem.length}"
    | _ => "unexpected result"

def expect (g : Surface.Graph) (m label : String) (k : Occurrence) (e : BehaviorEvidence)
    (want : BehaviorDecision) (limit : Nat := 4) : IO Unit := do
  let start ← IO.monoNanosNow
  let got := checkBehavior g m k limit e
  let elapsed := (← IO.monoNanosNow) - start
  let detail := s!"{g.entry}::{m} {label} limit={limit} expected {describe want}, actual {describe got}"
  unless same got want do throw (IO.userError s!"FAIL {detail}")
  IO.println s!"PASS {detail} check_ns={elapsed}"

def jump : Loop V := ⟨[], state 0, [state 2]⟩
def exchange : Occurrence := ⟨3, 0⟩
def exchanges : Lists :=
  ⟨[(exchange, .selected [.live, .live])], [], [⟨⟨2, 0⟩, false, [], []⟩], [], []⟩

def checkpoint (g : Surface.Graph) : IO Unit := do
  expect g "exchanges_bad" "jump" exchange (.refuted jump none)
    (.accepted exchanges (.refuted exchange jump)) 2
  -- Stuttering at 2 is a legal move, but jump remains enabled.
  let wait : Loop V := ⟨[state 0], state 2, []⟩
  expect g "exchanges_bad" "forged stutter" exchange (.refuted wait none) (.refused .unfair)
  IO.println "CHECKPOINT exchanges_bad"

def one (n : Int) : Tree := .node .leaf (state n) .leaf
def toggle : Tree := .node (one 0) (state 1) .leaf
def three : Tree := .node (one 0) (state 1) (one 2)
def states : List V := [state 0, state 1, state 2]

def context (g : Surface.Graph) (m : String) : IO BehaviorContext := do
  let .ok c := readB g m | throw (IO.userError s!"FAIL reading {m}")
  return c

-- Product generation belongs to this control module alone. Replay gets
-- just the tree and products, never a replacement formula or fairness.
def generate (c : TemporalContext) (vs : List V) (j : JudgedT) : IO Proof := do
  match Search.judge c vs (Search.waysOf c vs) j with
  | .holds p => return p
  | _ => throw (IO.userError "FAIL expected product from search")

def products (g : Surface.Graph) : IO Unit := do
  let c ← context g "exchanges_ok"
  let some j := c.temporal.at_ exchange | throw (IO.userError "FAIL missing property")
  let [a, b] := j.form.conjuncts | throw (IO.userError "FAIL expected two conjuncts")
  let vs := [state 0, state 1]
  let first ← generate (onePart c.temporal j a) vs { j with form := a }
  let second ← generate (onePart c.temporal j b) vs { j with form := b }
  let proof := BehaviorEvidence.holds toggle (.parts [first, second])
  expect g "exchanges_ok" "both conjuncts" exchange proof (.accepted exchanges (.holds [exchange] [])) 2
  expect g "exchanges_ok" "second conjunct missing" exchange
    (.holds toggle (.parts [first])) (.refused .product)
  expect g "exchanges_ok" "no fair continuation" exchange
    (.holds toggle (.parts [{ first with ways := .leaf }, second])) (.refused .continuation)
  expect g "exchanges_ok" "start missing" exchange
    (.holds (one 1) (.parts [first, second])) (.refused .initialCoverage)
  expect g "exchanges_ok" "successor missing" exchange
    (.holds (one 0) (.parts [first, second])) (.refused .closure)
  expect g "exchanges_ok" "cover cap" exchange proof (.refused .limit) 1
  expect g "exchanges_bad" "lasso cap" exchange (.refuted jump none) (.refused .limit) 1
  expect g "exchanges_bad" "unneeded cover" exchange
    (.refuted jump (some three)) (.refused .extraCover)
  expect g "exchanges_bad" "wrong property" ⟨3, 1⟩ (.refuted jump none) (.refused .selection)
  expect g "exchanges_bad" "wrong position" ⟨2, 0⟩ (.refuted jump none) (.refused .selection)
  expect g "exchanges_bad" "foreign edge" exchange
    (.refuted ⟨[], state 0, [state 1]⟩ none) (.refused .edge)
  expect g "exchanges_bad" "wrong start" exchange
    (.refuted ⟨[], state 2, [state 0]⟩ none) (.refused .lasso)
  expect g "exchanges_ok" "fair but property holds" exchange
    (.refuted ⟨[], state 0, [state 1]⟩ none) (.refused .lasso)

def whole (g : Surface.Graph) (m : String) (k : Occurrence) (r : Lists) : IO Unit := do
  let c ← context g m
  let some j := c.temporal.at_ k | throw (IO.userError s!"FAIL missing property {m}")
  let p ← generate c.temporal states j
  expect g m "whole product" k (.holds three (.whole p)) (.accepted r (.holds [k] []))

def bindings : IO Unit := do
  let g ← fixture "bound.spock"
  let listFor := fun (ns : List Int) =>
    BehaviorStatementV11.Lists.mk [(exchange, .selected [.live])] []
      (ns.map fun n => ⟨⟨2, 0⟩, false, ["i"], [.int n]⟩) [] []
  whole g "bound_ok" exchange (listFor [1, 2])
  -- Waiting at 1 is fair only when the binder excludes 2. Replay
  -- exactly that lasso against the original two-instance obligation.
  let l : Loop V := ⟨[state 0], state 1, []⟩
  expect g "bound_bad" "only i=1" exchange (.refuted l none)
    (.accepted (listFor [1]) (.refuted exchange l))
  expect g "bound_ok" "dropped i=2" exchange (.refuted l none) (.refused .unfair)

def visit : Occurrence := ⟨2, 0⟩

def schedule (strong viewed : Bool) : Lists :=
  ⟨[(visit, .selected [.live])], [],
    [⟨⟨3, 0⟩, false, [], []⟩, ⟨⟨3, 1⟩, strong, [], []⟩], [],
    if viewed then [⟨3, 1⟩] else []⟩

def viewed : IO Unit := do
  let g ← fixture "schedule.spock"
  let r := schedule true true
  let e := BehaviorEvidence.refuted jump (some three)
  whole g "changes_ok" visit r
  expect g "changes_bad" "closed view" visit e (.accepted r (.refuted visit jump))
  expect g "changes_bad" "omitted view cover" visit (.refuted jump none) (.refused .missingCover)
  expect g "changes_bad" "only loop states" visit
    (.refuted jump (some (.node (one 0) (state 2) .leaf))) (.refused .closure)
  expect g "changes_bad" "view cover cap" visit e (.refused .limit) 2
  expect g "changes_ok" "changed view" visit e (.refused .unfair)
  expect g "strong_bad" "weak enter" visit (.refuted jump none)
    (.accepted (schedule false false) (.refuted visit jump))
  expect g "strong_ok" "strong enter" visit (.refuted jump none) (.refused .unfair)

-- The bypass action visits only 0 and 2 on this loop. Its view fails at
-- the other reachable state, 1. Every guard except sees must still pass.
def offLoop (file : String) (why : BehaviorError) : IO Unit := do
  let g ← fixture file
  let m := "changes_bad"
  let c ← context g m
  let e := BehaviorEvidence.refuted jump (some three)
  let withoutSees := decide (behaviorSize e ≤ 4) && c.refined.steps.context.constraints.isEmpty &&
    c.refined.steps.properties.isEmpty && (selectionError c visit).isNone &&
    BehaviorStatementV11.describes g m .Full [] none [] (behaviorLists c) c.program.scope
      (behaviorOutcome visit e) && brokenT c.temporal visit jump && !c.model.views.isEmpty &&
    (checkCoverB c three).isNone
  let answers := c.model.expansion.fairness.answered
  unless withoutSees && !(c.sees three) && answers (state 0) && !answers (state 1) &&
      answers (state 2) do
    throw (IO.userError s!"FAIL {file} expected only sees to fail at 1")
  IO.println s!"PASS {file} expected acceptance without sees, actual all other guards passed"
  expect g m "off-loop view at 1" visit e (.refused why)

def unsupported : IO Unit := do
  let g ← fixture "unread.spock"
  expect g "changes_bad" "unread view" visit (.refuted jump (some three)) (.refused .unreadFairness)
  let g ← fixture "refinement.spock"
  expect g "follows_ok" "request" visit (.refuted jump none) (.refused .refinement)
  let g ← fixture "mixed.spock"
  expect g "filtered" "constraint" visit (.refuted jump none) (.refused .filters)
  expect g "stepped" "step property" visit (.refuted jump none) (.refused .steps)
  expect g "omitted" "extra expectation" visit (.refuted jump none) (.refused .description)
  expect g "two" "multiple properties" visit (.refuted jump none) (.refused .selection)
  expect g "empty_domain" "vacant clause" visit (.refuted jump none) (.refused .vacant)

def run : IO Unit := do
  let g ← fixture "linear.spock"
  checkpoint g
  products g
  bindings
  viewed
  offLoop "fault.spock" .viewFault
  offLoop "gap.spock" .viewGap
  unsupported

end F0.V11.Compiled.BehaviorChecks

def main : IO Unit := F0.V11.Compiled.BehaviorChecks.run
