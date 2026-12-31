import EmptyStep
import ReachControls
import Lean.Elab.Command
import Lean.Util.CollectAxioms

namespace F0.V11.Compiled.EmptyStepChecks

open ReachChecks (fixture)

set_option Elab.async false
set_option maxRecDepth 65536
set_option maxHeartbeats 8000000

open Lean in
run_cmd do
  for root in [``StepEvidence, ``StepError, ``StepDecision, ``successorRows, ``edgeError,
      ``replayStep, ``replayStep_sound, ``stepScope, ``stepScope_sound, ``evidenceSize, ``checkStep,
      ``checkStep_sound, ``checkStep_exclusive, ``EmptyProposal, ``EmptyError, ``EmptyReply,
      ``EmptyReply.rules, ``EmptyReply.scope, ``EmptyReply.outcome, ``checkEmptyStep,
      ``checkEmptyStep_sound] do
    let axs ← collectAxioms root
    for ax in axs do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected dependency {ax} in {root}"
    logInfo m!"AXIOMS {root} {axs.toList}"

def limits : ReachLimits := ⟨10000, 10000, 10000, 10000, 67108864, 1000000⟩

def propose (g : Surface.Graph) (m : String) : IO EmptyProposal := do
  let .ok (plan, _) := prepare g m | throw (.userError s!"prepare {m}")
  let .ok c := readR g m .states | throw (.userError s!"read {m}")
  let raw ← IO.ofExcept ((BoundedReach.explore c limits).mapError reprStr)
  let evidence := match raw with
    | .closed t _ rows => StepEvidence.tree t rows
    | .edge tr i => .edge tr i
    | .state tr i => .state tr i
  return ⟨c.steps.setting, StepStatementV11.uncovered plan, evidence⟩

def refuse (g : Surface.Graph) (m label : String) (p : EmptyProposal) (why : EmptyError)
    (limit : Nat := limits.states) : IO Unit := do
  let .error got := checkEmptyStep g m limit p | throw (.userError s!"{m} accepted {label}")
  unless got = why do throw (.userError s!"{label} expected {repr why}, got {repr got}")
  IO.println s!"REFUSED {m} {label} {repr got}"

def ghost (stage : Nat) (hold : Bool) (revs : Int) (once hist since pd naive : Bool) : V :=
  .con 0 [.con stage [], .bool hold, .int revs, .bool once, .bool hist, .bool since,
    .bool pd, .bool naive]

def first := ghost 0 false 0 false true false false false
def signedState := ghost 1 false 0 true true true true true
def readyState := ghost 2 false 0 true false true true true

def accept (g : Surface.Graph) (m : String) (forward : List V) : IO EmptyProposal := do
  let p ← propose g m
  let o ← IO.ofExcept ((checkEmptyStep g m forward.length p).mapError reprStr)
  let .violation tr (.predicateFalse slot) := o.outcome | throw (.userError s!"wrong outcome {m}")
  unless o.rules = ⟨10, []⟩ ∧ o.scope.omitted = [("expect", 11)] ∧
      tr.reverse = forward ∧ slot = 0 do throw (.userError s!"wrong binding or witness {m}")
  IO.println s!"ACCEPT {m} steps@{o.rules.position} [] projected expect@{o.expectPosition} predicateFalse {slot} states={tr.length}"
  return p

def checkpoint : IO Unit := do
  let g ← fixture "history_idioms.spock"
  let m := "skip_ghost"
  let ready := ghost 2 false 0 false false false true true
  let shipped := ghost 3 false 0 false false false true true
  let p ← accept g m [first, ready, shipped]
  let .refused .noRules := checkStep g m 3 ⟨10, []⟩ p.evidence
    | throw (.userError "expected original refusal")
  refuse g m "full" { p with omitted := [] } .staleScope
  refuse g m "shifted expect" { p with omitted := [("expect", 12)] } .staleScope
  refuse g m "shifted list" { p with rules := some ⟨11, []⟩ } .staleListing
  refuse g m "absent echo" { p with rules := none } .staleListing
  refuse g m "one short" p .limit 2
  refuse g m "shifted slot" { p with evidence := .state [shipped, ready, first] 1 } (.replay .stateFailure)
  refuse g m "missing edge" { p with evidence := .state [shipped, first] 0 } (.replay .stateFailure)
  refuse g m "edge answer" { p with evidence := .edge [shipped, ready, first] 0 } .edge
  IO.println "CHECKPOINT 170"

def controls : IO Unit := do
  let g ← fixture "history_idioms.spock"
  let held := ghost 0 true 0 false true false true true
  let _ ← accept g "naive_prev_distinct" [first, held, ghost 0 true 0 false true false true false]
  let _ ← accept g "revise_ready_ghost" [first, signedState, readyState,
    ghost 0 false 1 true false false true true, ghost 4 false 1 true false false true true]
  let _ ← accept g "ship_held_ghost" [first, signedState, readyState,
    ghost 2 true 0 true false true true true, ghost 3 true 0 true false true false false]
  refuse g "skip_step" "171 nonempty" (← propose g "skip_step") .nonempty
  let b ← fixture "boundary.spock"
  for (m, why) in [("absent", EmptyError.missing), ("safe_model", .safe),
      ("plain", .projection), ("extra", .projection)] do
    refuse b m "source" (← propose b m) why

end F0.V11.Compiled.EmptyStepChecks

open F0.V11.Compiled.EmptyStepChecks in
def main : List String → IO Unit
  | ["checkpoint"] => checkpoint
  | ["controls"] => controls
  | _ => throw (.userError "expected checkpoint or controls")
