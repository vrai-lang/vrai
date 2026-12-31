import StepBind
import StepFeed
import ReachControls
import Lean.Elab.Command
import Lean.Util.CollectAxioms

namespace F0.V11.Compiled.StepBindChecks

open ReachChecks (fixture values)
open SourceDraft (Setting)

set_option Elab.async false
set_option maxRecDepth 65536
set_option maxHeartbeats 8000000

open Lean in
run_cmd do
  for root in [``StepEvidence, ``StepError, ``StepDecision, ``successorRows, ``edgeError,
      ``replayStep, ``replayStep_sound, ``stepScope, ``stepScope_sound, ``evidenceSize, ``checkStep,
      ``checkStep_sound, ``checkStep_exclusive, ``StepRequest, ``StepProposal, ``StepBindError,
      ``StepReply, ``StepRequest.matchesGraph, ``StepEvidence.edges, ``checkStepBind,
      ``StepEvidence.Records, ``StepBinding, ``checkStepBind_sound, ``checkStepBind_exclusive] do
    let axs ← collectAxioms root
    for ax in axs do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected dependency {ax} in {root}"
    logInfo m!"AXIOMS {root} {axs.toList}"

def limits : ReachLimits := ⟨10000, 10000, 10000, 10000, 67108864, 1000000⟩

def propose (g : Surface.Graph) (m : String) : IO StepProposal := do
  let .ok (plan, _) := prepare g m | throw (.userError s!"prepare {m}")
  let r : StepRequest := ⟨g.entry ++ "#" ++ m, g.entry, g.files.map (·.path), m, limits.states, limits.steps⟩
  match feedStep g m limits with
  | .error why => throw (.userError s!"{m} feed refused {repr why}")
  | .ok (rules, e) => return ⟨r, rules, StepStatementV11.uncovered plan, e⟩

def refuse (g : Surface.Graph) (r : StepRequest) (p : StepProposal)
    (test : String) (why : StepBindError) : IO Unit := do
  let .error got := checkStepBind r g p | throw (.userError s!"{test} accepted")
  unless got = why do throw (.userError s!"{test} expected {repr why}, got {repr got}")
  IO.println s!"PASS {r.model} {test} refused {repr got}"

inductive Want where
  | safe (states edges : Nat)
  | edge (forward : List V) (slot : Nat)
  | state (forward : List V) (slot : Nat)

def accept (g : Surface.Graph) (p : StepProposal) (rules : Listing)
    (omitted : List Setting) (want : Want) : IO Unit := do
  let r := p.echo
  let o ← match checkStepBind r g p with
    | .error why => throw (.userError s!"{r.model} refused {repr why}")
    | .ok reply => pure reply
  let label := s!"{o.request.requestId} steps@{o.rules.position} {o.rules.names} omitted={repr o.scope.omitted}"
  unless o.request = r ∧ o.rules = rules ∧ o.scope.omitted = omitted do
    throw (.userError s!"wrong reply {label}")
  match want, o.outcome, o.evidence with
  | .safe n k, .safe, .tree t rows =>
    unless t.count == n && rows.length == n && o.evidence.edges == k do
      throw (.userError s!"{label} wrong cover")
    IO.println s!"PASS {label} safe states={n} edges={k}"
  | .edge path i, .stepViolation tr (.stepPropertyFalse j), .edge xs k =>
    unless tr.reverse = path ∧ tr = xs ∧ i = j ∧ i = k do
      throw (.userError s!"{label} wrong edge or slot {j} length={tr.length}")
    IO.println s!"PASS {label} stepPropertyFalse slot={j} states={tr.length}"
  | .state path i, .violation tr (.predicateFalse j), .state xs k =>
    unless tr.reverse = path ∧ tr = xs ∧ i = j ∧ i = k do
      throw (.userError s!"{label} wrong state or slot {j}")
    IO.println s!"PASS {label} predicateFalse slot={j} states={tr.length}"
  | _, _, _ => throw (.userError s!"{label} wrong outcome or evidence")

def packet (tx left : Int) : V := .con 0 [.int 18446744073709551615, .int tx, .int left]

def checkpoint : IO Unit := do
  let g ← fixture "sequence_window.spock"
  let rules : Listing := ⟨3, ["sequence_advances"]⟩
  let good ← propose g "wrap_safe"
  accept g good rules [] (.safe 3 2)
  let bad ← propose g "clamped_sequence"
  accept g bad rules [("expect", 5)] (.edge [packet 254 2, packet 255 1, packet 255 0] 0)
  let h ← fixture "history_idioms.spock"
  let skip ← propose h "skip_step"
  let first := V.con 0 [.con 0 [], .bool false, .int 0, .bool false, .bool true,
    .bool false, .bool false, .bool false]
  let ready := V.con 0 [.con 2 [], .bool false, .int 0, .bool false, .bool false,
    .bool false, .bool true, .bool true]
  accept h skip ⟨10, ["s_ready_from_signed"]⟩ [("expect", 11)] (.edge [first, ready] 0)
  refuse h skip.echo { skip with omitted := [] } "promotion to full" .scope
  refuse h skip.echo { skip with omitted := [("expect", 12)] } "wrong omission" .scope
  IO.println "CHECKPOINT 43 44 171"

def tampering : IO Unit := do
  let g ← fixture "duties.spock"
  let p ← propose g "unit_ok"
  let r := p.echo
  refuse g r { p with echo := { r with requestId := "another" } } "request echo" .request
  refuse g r { p with echo := { r with model := "unit_bad" } } "model echo" .request
  refuse (← fixture "paths.spock") r p "different graph" .graph
  let .tree t [row, back] := p.evidence | throw (.userError "expected cycle")
  unless back = values [0] do throw (.userError "expected return to 0")
  refuse g r { p with evidence := .tree t [row, []] } "return removed" (.replay .successors)
  refuse g r { p with rules := ⟨3, ["unit"]⟩ } "shifted position" (.replay .staleListing)
  let small := { r with maxStates := 1 }
  refuse g small { p with echo := small } "state limit" (.replay .limit)
  let short := { r with maxSteps := 1 }
  refuse g short { p with echo := short } "return exceeds step limit" .steps
  let fan ← fixture "step_props.spock"
  let ordered ← propose fan "ordered"
  let rules : Listing := ⟨3, ["rises", "not_from_two", "never_four"]⟩
  accept fan ordered rules [] (.edge (values [0, 1, 4]) 2)
  refuse fan ordered.echo { ordered with rules := ⟨3, ["rises", "never_four", "not_from_two"]⟩ }
    "swapped methods" (.replay .staleListing)
  let viaTwo := values [4, 2, 0]
  accept fan { ordered with evidence := .edge viaTwo 1 } rules [] (.edge viaTwo.reverse 1)
  refuse fan ordered.echo { ordered with evidence := .edge viaTwo 2 }
    "later false slot" (.replay .stepFailure)
  accept fan (← propose fan "bad_state") ⟨3, ["never_four"]⟩ [] (.state (values [0, 1, 4]) 0)

-- Compare the raw outcome and every state, independent of the expectation-graded exit.
def ordinary (file model rule : String) (bad : Bool) : IO Unit := do
  let raw ← IO.FS.readFile (model ++ ".ordinary")
  let doc ← IO.ofExcept (Lean.Json.parse raw)
  let result ← IO.ofExcept do
    let spec ← doc.getObjValAs? String "spec"
    let name ← doc.getObjValAs? String "model"
    let unchecked ← (← doc.getObjVal? "unchecked").getArr?
    let outcome ← doc.getObjVal? "outcome"
    let kind ← outcome.getObjValAs? String "kind"
    let steps ← (← doc.getObjVal? "trace").getArr?
    let ns ← steps.toList.mapM fun step => do
      (← step.getObjVal? "state").getObjValAs? Int "n"
    let methodName := (outcome.getObjValAs? String "name").toOption
    return (spec, name, unchecked.isEmpty, kind, methodName, ns)
  let expected : String × Option String × List Int :=
    if bad then ("step_property", some ("State::" ++ rule), [0, 2]) else ("ok", none, [])
  unless result = (file, model, true, expected) do throw (.userError s!"ordinary mismatch {repr result}")
  IO.println s!"ORDINARY {repr result}"

def pair (file stem rule : String) (projected : Bool) : IO Unit := do
  let g ← fixture file
  let rules : Listing := ⟨2, [rule]⟩
  let yes := stem ++ "_ok"
  let no := stem ++ "_bad"
  ordinary file yes rule false
  ordinary file no rule true
  let good ← propose g yes
  if projected then
    refuse g good.echo good "projected safe" (.replay .projection)
  else
    accept g good rules [] (.safe 2 2)
  let bad ← propose g no
  accept g bad rules (if projected then [("expect", 3)] else []) (.edge (values [0, 2]) 0)

end F0.V11.Compiled.StepBindChecks

open F0.V11.Compiled.StepBindChecks in
def main : List String → IO Unit
  | ["checkpoint"] => checkpoint
  | ["controls"] => do
    tampering
    pair "duties.spock" "unit" "unit" false
    pair "paths.spock" "follows_toggle" "follows_toggle" false
    pair "expectations.spock" "step" "unit" true
  | _ => throw (.userError "expected checkpoint or controls")
