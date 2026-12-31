import Refinement
import V11RefineSearch
import Lean.Elab.Command
import Lean.Util.CollectAxioms

namespace F0.V11.Compiled.RefinementControls

set_option Elab.async false
set_option maxRecDepth 65536
set_option maxHeartbeats 8000000

open Lean in
run_cmd do
  for root in [``RefinementBinding, ``bindingFor, ``RefinementEvidence, ``refinementOutcome,
      ``RefinementLimits, ``RefinementError, ``RefinementDecision, ``loadErrorR,
      ``selectionR, ``stateErrorR, ``imageErrorR, ``startErrorR,
      ``traceErrorR, ``coverBudgetR, ``limitsR, ``treeErrorR,
      ``replayRefinement, ``replayRefinement_sound, ``contextR, ``checkRefinement,
      ``checkRefinement_sound] do
    let axs ← collectAxioms root
    for ax in axs do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected dependency {ax} in {root}"
    logInfo m!"AXIOMS {root} {axs.toList}"

def state (x : Int) : V := .con 0 [.int x]

def climb : List V := [4, 3, 2, 1, 0].map state
def five : Tree := build climb.reverse
def slot : Occurrence := ⟨3, 0⟩
def cap (name : String := "capped") (spec : String := "count") (index : Nat := 0) :
    RefinementBinding :=
  let high := "controls/refine/high.spock"
  ⟨⟨3, index⟩, ["high", spec], ["State", name], high, "controls/refine/low.spock", high, high⟩

def selected (labels : List RefinementBinding) : List (Occurrence × Standing) :=
  labels.map fun l => (l.slot, .selected)

def same : RefinementDecision → RefinementDecision → Bool
  | .refused a, .refused b => decide (a = b)
  | .accepted a .safe, .accepted b .safe => decide (a = b)
  | .accepted a (.refinementViolation tr f), .accepted b (.refinementViolation us h) =>
    decide (a = b ∧ tr = us ∧ f = h)
  | _, _ => false

def describe : RefinementDecision → String
  | .refused why => s!"refused {repr why}"
  | .accepted rs .safe => s!"full safe {rs.map (fun r => Search.occurrenceText r.1)}"
  | .accepted _ (.refinementViolation tr f) =>
    let kind := match f with | .start _ => "start" | .step _ => "step"
    s!"full {kind} {Search.occurrenceText f.at_} {Lean.Json.compress (.arr (tr.map V.toJson).toArray)}"
  | _ => "unexpected outcome"

def expect (g : Surface.Graph) (m label : String) (labels : List RefinementBinding)
    (e : RefinementEvidence) (want : RefinementDecision) (lim : RefinementLimits := ⟨30, 200⟩) :
    IO Unit := do
  let start ← IO.monoNanosNow
  let got := checkRefinement g m labels lim e
  let ns := (← IO.monoNanosNow) - start
  let detail := s!"{g.entry}::{m} {label} expected {describe want}, actual {describe got}"
  unless same got want do throw (IO.userError s!"FAIL {detail}")
  IO.println s!"PASS {detail} check_ns={ns}"

def success (labels : List RefinementBinding) : RefinementDecision :=
  .accepted (selected labels) .safe

def failure (labels : List RefinementBinding) (tr : List V) (f : RefineFailure) :
    RefinementDecision := .accepted (selected labels) (.refinementViolation tr f)

def checkpoint (g : Surface.Graph) : IO Unit := do
  -- low:68-80,112-124 and high:24-28. Same concrete states, only
  -- capped stutters on 3 -> 4. V11RefineControls:110-152.
  let capped := [cap "capped"]
  let illegal := [cap "same"]
  expect g "capped" "five" capped (.holds five) (success capped) ⟨5, 5⟩
  expect g "illegal" "same-closed-tree" illegal (.holds five) (.refused .illegalEdge)
  expect g "illegal" "climb" illegal (.fails climb (.step slot)) (failure illegal climb (.step slot))
  expect g "illegal" "truncated" illegal (.fails climb.tail (.step slot)) (.refused .invalidTrace)
  expect g "illegal" "missing-start" illegal (.fails (climb.take 4) (.step slot)) (.refused .invalidTrace)
  expect g "illegal" "position" illegal (.fails climb (.step ⟨4, 0⟩)) (.refused .wrongOccurrence)
  expect g "illegal" "index" illegal (.fails climb (.step ⟨3, 1⟩)) (.refused .wrongOccurrence)
  IO.println "CHECKPOINT capped and illegal"

def lowCases (g : Surface.Graph) : IO Unit := do
  let capped := [cap "capped"]
  let illegal := [cap "same"]
  let twice := [cap "capped", cap "capped" "count" 1]
  let second := [cap "capped", cap "same" "count" 1]
  let tree := RefinementEvidence.holds five
  let trail := RefinementEvidence.fails climb (.step slot)
  -- low:126-169. Distinct occurrences survive even for equal maps.
  expect g "stutters" "unchanged" [cap "still"] tree (success [cap "still"])
  expect g "twice" "duplicates" twice tree (success twice)
  expect g "second" "first-alone" second tree (.refused .illegalEdge)
  expect g "second" "wrong-index" second trail (.refused .wrongOccurrence)
  expect g "second" "cannot-promote" second (.fails climb (.step ⟨3, 1⟩)) (.refused .pending)
  expect g "one_fair" "open-target" [cap "capped", cap "capped" "fair" 1] tree (.refused .fairTarget)
  -- low:191-218. A legal 1 -> 4 must not mask the raw 2 -> 4.
  expect g "bad_start" "safe-label" capped tree (.refused .unmatchedStart)
  expect g "bad_start" "start" capped (.fails [state 1] (.start slot))
    (failure capped [state 1] (.start slot))
  expect g "excluded_step" "state-filter" illegal tree (.refused .filters)
  expect g "excluded_step_by_step" "step-filter" illegal trail (.refused .filters)
  let shared := [cap "shared"]
  let revisit := [4, 2, 0].map state
  expect g "shared" "revisit" shared tree (.refused .illegalEdge)
  expect g "shared" "legal-incoming" shared (.fails ([4, 1, 0].map state) (.step slot))
    (.refused .invalidTrace)
  expect g "shared" "illegal-incoming" shared (.fails revisit (.step slot))
    (failure shared revisit (.step slot))
  -- low:220-252, high:34-53. Both labels must refuse a fault.
  let missing := [cap "undefined" "free"]
  let branch := [cap "capped" "branching"]
  let initFault := [cap "capped" "beginning"]
  expect g "undefined" "tree" missing tree (.refused .mapFault)
  expect g "undefined" "trace" missing trail (.refused .mapFault)
  expect g "faulting_start" "tree" initFault tree (.refused .specInitFault)
  expect g "faulting_start" "trace" initFault (.fails [state 0] (.start slot)) (.refused .specInitFault)
  expect g "faulting_branch" "tree" branch tree (.refused .specNextFault)
  expect g "faulting_branch" "trace" branch (.fails climb.tail (.step slot)) (.refused .specNextFault)
  expect g "undefined_second" "fault-before-failure" [cap "same", cap "undefined" "free" 1] trail
    (.refused .mapFault)
  -- low:255-324. A later failure cannot hide a prior one.
  expect g "property_first" "listed-steps" illegal trail (.refused .steps)
  expect g "invariant_first" "state-first" illegal trail (.refused .invariant)
  expect g "early" "earlier-edge" [cap "split"] trail (.refused .invalidTrace)
  expect g "too_many" "set-budget" [cap "capped" "many"] tree (.refused .gap)
  expect g "unsupported" "open-map" [cap "capped" "worded", cap "capped" "count" 1] tree
    (.refused .unsupported)
  expect g "none" "no-request" [] tree (.refused .noRequest)
  expect g "capped" "missing-start" capped (.holds (build [state 4])) (.refused .initialCoverage)
  expect g "capped" "missing-successor" capped (.holds (build climb.tail.reverse)) (.refused .closure)
  expect g "capped" "state-budget" capped tree (.refused .stateLimit) ⟨4, 5⟩
  expect g "capped" "raw-steps" capped tree (.refused .stepLimit) ⟨5, 4⟩
  expect g "illegal" "state-budget" illegal trail (.refused .stateLimit) ⟨4, 4⟩
  expect g "illegal" "hop-budget" illegal trail (.refused .stepLimit) ⟨5, 3⟩

def extras (g : Surface.Graph) : IO Unit := do
  let labels := [{ cap "capped" with mapFile := "controls/refine/extras.spock" }]
  expect g "omitted" "expect" labels (.holds five) (.refused .omitted)
  expect g "empty_steps" "empty-listing" labels (.holds five) (.refused .steps)
  expect g "vacant" "empty-start" labels (.holds five) (.refused .emptyStart)
  expect g "stuck" "deadlock" labels (.holds five) (.refused .deadlock)
  let sameMap := [{ cap "same" with mapFile := "controls/refine/extras.spock" }]
  expect g "stuck_illegal" "endpoint-deadlock" sameMap (.fails climb (.step slot)) (.refused .deadlock)

def increment (owner spec method : String) (index : Nat) : RefinementBinding :=
  let file := "spock/specs/increment_" ++ spec ++ ".spock"
  ⟨⟨2, index⟩, ["increment_" ++ spec, "main"], ["State", method], file,
    "spock/specs/increment_" ++ owner ++ ".spock", file, file⟩

/-- The old search supplies candidate data only. Neither its context nor its
result selects a request or justifies an outcome. -/
def propose (g : Surface.Graph) : IO Search.FoundR := do
  match readR g "two_threads" .finite with
  | .error why => throw (IO.userError (Search.describe why))
  | .ok c => return Search.exploreR c 30

def counters : IO Unit := do
  -- increment_locked:89-96 and V11RefineTargets:61-82.
  let locked ← graphFile "increment_locked.json"
  let a := increment "locked" "abstract" "as_abstract" 0
  let b := increment "locked" "racy" "as_racy" 1
  let .closed vs ← propose locked | throw (IO.userError "locked search")
  unless vs.length == 9 do throw (IO.userError "locked state count")
  let t := RefinementEvidence.holds (build vs)
  expect locked "two_threads" "187-nine-states" [a, b] t (success [a, b])
  expect locked "two_threads" "missing-map" [a] t (.refused .binding)
  expect locked "two_threads" "swapped-maps"
    [{ a with mapPath := b.mapPath }, { b with mapPath := a.mapPath }] t (.refused .binding)
  expect locked "two_threads" "wrong-import" [{ a with initFile := b.initFile }, b] t (.refused .binding)
  expect (← graphFile "swapped.json") "two_threads" "source-swap" [a, b] t (.refused .source)
  expect (← graphFile "missing.json") "two_threads" "source-missing" [a, b] t (.refused .source)
  -- increment_racy:43-68, V11RefineTargets:88-115. Both read zero, both
  -- finish, but the counter is one. The concrete model uses spec = main.
  let racy ← graphFile "increment_racy.json"
  let r := [increment "racy" "abstract" "as_abstract" 0]
  let .refinement tr f ← propose racy | throw (IO.userError "racy search")
  let last : V := .con 0 [.list [.con 0 [.int 1, .con 2 []], .con 0 [.int 2, .con 2 []]],
    .int 1, .list [.con 0 [.int 1, .int 0], .con 0 [.int 2, .int 0]]]
  unless decide (tr.length = 5 ∧ tr.head? = some last) do throw (IO.userError "racy endpoint")
  expect racy "two_threads" "188-lost-update" r (.fails tr f) (failure r tr (.step ⟨2, 0⟩))

end F0.V11.Compiled.RefinementControls

open F0.V11 F0.V11.Compiled.RefinementControls in
def main : IO Unit := do
  let g ← graphFile "low.json"
  checkpoint g
  lowCases g
  extras (← graphFile "extras.json")
  counters
