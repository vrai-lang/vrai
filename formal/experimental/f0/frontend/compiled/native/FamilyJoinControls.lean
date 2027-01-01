import NativeMain
import Lean.Elab.Command
import Lean.Elab.GuardMsgs
import Lean.Util.CollectAxioms

/-! Exercise the proposal boundary of the same dispatcher as the framed program.
The frame tests in the recipe use the real source digests and executable. -/
namespace F0.V11.Compiled.JoinControls

set_option Elab.async false
set_option maxRecDepth 65536
set_option maxHeartbeats 8000000

open Lean in
run_cmd do
  for root in [``checkFamilyBytes, ``checkFamilyBytes_sound, ``checkFamilyBytes_exclusive,
      ``stepRoute, ``checkStepBytes, ``checkStepBytes_exclusive, ``StepJoin.render, ``TypeJoin.checkTypeBytes,
      ``TypeJoin.checkTypeBytes_sound, ``TypeJoin.checkTypeBytes_exclusive, ``TypeJoin.render, ``familyPayload,
      ``DutyJoin.checkDutyBytes_sound, ``BranchMany.check_sound, ``FairMap.check_sound,
      ``NativeFair.read, ``NativeFair.check, ``NativeFair.check_sound, ``FairViolation.check, ``FairViolation.check_sound] do
    let axs ← collectAxioms root
    unless axs.all (fun ax => [``propext, ``Classical.choice, ``Quot.sound].contains ax) do
      throwError "unexpected dependency {root} {axs.toList}"
    logInfo m!"AXIOMS {root} {axs.toList}"

-- Probe the sealed constructors from a different Lean module. The
-- unchanged fields are already well typed, including dependent proofs.
#guard_msgs (drop info) in
#check_failure StepJoin.Checked.mk
#guard_msgs (drop info) in
#check_failure StepReply.mk
#guard_msgs (drop info) in
#check_failure (fun (r : RequestBytes) (g : Surface.Graph) (b : ByteArray) (x : StepJoin.Checked r g b) =>
  ({ x with proposal := x.proposal } : StepJoin.Checked r g b))
#guard_msgs (drop info) in
#check_failure (fun (r : RequestBytes) (g : Surface.Graph) (b : ByteArray) (_x : StepJoin.Checked r g b) =>
  (⟨_x.proposal, _x.reply, _x.decoded, _x.bound⟩ : StepJoin.Checked r g b))
#guard_msgs (drop info) in
#check_failure (fun (r : RequestBytes) (g : Surface.Graph) (b : ByteArray) (_x : StepJoin.Checked r g b) =>
  ({ proposal := _x.proposal, reply := _x.reply, decoded := _x.decoded, bound := _x.bound } : StepJoin.Checked r g b))
#guard_msgs (drop info) in
#check_failure (fun (x : StepReply) =>
  ({ x with request := x.request } : StepReply))
#guard_msgs (drop info) in
#check_failure (fun (_x : StepReply) =>
  (⟨_x.request, _x.scope, _x.rules, _x.outcome, _x.evidence⟩ : StepReply))
#guard_msgs (drop info) in
#check_failure (fun (_x : StepReply) =>
  ({ request := _x.request, scope := _x.scope, rules := _x.rules, outcome := _x.outcome, evidence := _x.evidence } : StepReply))

private def describe : Reason → String
  | .invalid s => "invalid " ++ s
  | .unsupported s => "unsupported " ++ s
  | .exhausted s => "exhausted " ++ s

private def fixture (model : String) : IO (RequestBytes × Surface.Graph) := do
  let file := "join.spock"
  let raw ← IO.FS.readFile (file ++ ".json")
  let g ← IO.ofExcept (Lean.Json.parse raw >>= Surface.decodeGraph)
  let src ← IO.FS.readBinFile file
  unless g.entry == file && g.models.contains model do throw (IO.userError "wrong fixture")
  return (⟨3, "fixture/" ++ model, file, [⟨file, src, "fixture"⟩], raw.toUTF8, model, .plain,
    ⟨10000, 10000, 67108864, 30000⟩⟩, g)

private def exercise (r : RequestBytes) (g : Surface.Graph) (expected : List String)
    (result : String) (producer : RequestBytes → Surface.Graph → Except Reason ByteArray) :
    IO Unit := do
  let calls ← IO.mkRef ([] : List String)
  let answer ← dispatchNative r g (fun s => calls.modify (s :: ·)) producer
  let log := (← calls.get).reverse
  let actual := match answer with
    | .inr o => match o.finding with
      | .holds => "holds"
      | .loop _ _ => "loop"
      | _ => "unexpected witness"
    | .inl (.refused why) => describe why
    | .inl _ => "wrong route"
  unless log == expected && actual == result do
    throw (IO.userError s!"{r.model}: expected {expected} {result}, got {log} {actual}")
  IO.println s!"JOIN {r.model} {log} {actual}"

private def controls : IO Unit := do
  let (r, g) ← fixture "arrives_ok"
  let (bad, _) ← fixture "arrives_bad"
  let both := ["produce v3 Temporal", "check v3"]
  exercise r g both "holds" proposeFamily
  exercise bad g both "loop" proposeFamily
  let .inr checked ← dispatchNative r g (fun _ => pure ()) proposeFamily
    | throw (IO.userError "no checked family")
  let .ok (payload, 0) := familyPayload 16777216 checked
    | throw (IO.userError "expected held reply")
  let .ok (_, 0) := familyPayload payload.size checked
    | throw (IO.userError "rejected exact size")
  let .error (.exhausted "reply too large") := familyPayload (payload.size - 1) checked
    | throw (IO.userError "published oversized family")
  IO.println "PASS exact family reply cap and one-byte overflow"
  exercise r g both "invalid trailing" fun req graph => (proposeFamily req graph).map (·.push 0)
  exercise r g ["produce v3 Temporal"] "exhausted states" fun _ _ => .error (.exhausted "states")
  let prior ← IO.ofExcept (Family.deriveRoute g "no_fair")
  let d ← IO.ofExcept (Family.deriveRoute g r.model)
  unless prior.place.position != d.place.position do throw (IO.userError "same property position")
  let bytes ← IO.ofExcept ((proposeFamily r g).mapError describe)
  let e ← IO.ofExcept (Family.Read.decode r d bytes)
  exercise r g both "invalid occurrence" fun req _ =>
    Family.Write.encode req { d with place := prior.place } e
  exercise { r with limits.budget := 67108865 } g [] "exhausted proposal budget too large" proposeFamily
  for (name, reason) in [("several", "property count"), ("cut", "mixed duties"),
      ("empty_past", "fairness")] do
    let (x, h) ← fixture name
    exercise x h [] ("unsupported " ++ reason) proposeFamily

-- Only file and model go in. Rust compares its independently derived plan
-- with every projected field, even for models that fault during search.
private def comparePlans : IO Unit := do
  unless ← System.FilePath.pathExists "requests" do return
  let mut result := ""
  for row in ← IO.FS.lines "requests" do
    let [file, model] := row.splitOn "\t" | throw (IO.userError "bad request")
    let raw ← IO.FS.readFile ("graphs/" ++ file ++ ".json")
    let g ← IO.ofExcept (Lean.Json.parse raw >>= Surface.decodeGraph)
    let p ← IO.ofExcept (Family.deriveRoute g model)
    let duties := dutiesOf p.target.base.steps.context.base
    let some fields := p.target.description.bind (familyMetadata p.labels duties p.place)
      | throw (IO.userError s!"{file} {model} missing description")
    let metadata := Lean.Json.mkObj (("statement", .str (p.target.kind.name ++ "StatementV11.Claim")) :: fields)
    result := result ++ (Lean.Json.arr #[.str file, .str model, metadata]).compress ++ "\n"
  IO.FS.writeFile "metadata.jsonl" result

private def branchControls : IO Unit := do
  let file := "branch.spock"
  let raw ← IO.FS.readFile (file ++ ".json")
  let g ← IO.ofExcept (Lean.Json.parse raw >>= Surface.decodeGraph)
  let src ← IO.FS.readBinFile file
  let request : RequestBytes := ⟨8, "test", file, [⟨file, src, "fixture"⟩], raw.toUTF8, "both",
    .plain, ⟨10000, 10000, 67108864, 30000⟩⟩
  let t : Tree := .node .leaf (.con 0 [.int 0]) (.node .leaf (.con 0 [.int 1]) .leaf)
  let cases : List (String × BranchMany.Refusal) := [
    ("filtered", .constraints), ("mixed", .mixed), ("omitted", .omitted),
    ("broken", .refinement), ("both", .closure), ("faulty", .predicate),
    ("no_steps", .emptySteps), ("bare", .noProperties)]
  let mut passed := true
  for (m, why) in cases do
    let tree := if m == "both" then Tree.node .leaf (.con 0 [.int 0]) .leaf else t
    let marks := match readW g m with
      | .ok c => c.judged.map fun j => (j.at_, Marks.leaf)
      | _ => []
    let actual : Option BranchMany.Refusal := match BranchMany.check g m 1000 ⟨tree, marks⟩ with
      | .ok _ => none
      | .error x => some x
    IO.println s!"BRANCH {m} expected {repr why}, got {repr actual}"
    unless actual = some why do passed := false
  for v in [6, 8, 9] do
    let .error (.unsupported "empty fairness") :=
        Joint.run { request with schemaVersion := v, model := "empty_fair" } g
      | throw (IO.userError s!"empty fairness v{v}")
  unless passed do throw (IO.userError "wrong branch refusal")
  IO.println "PASS empty fairness v6/v8/v9"

private def listings : IO Unit := do
  let mut passed := true
  for (v, file, m, expected) in [
      (6, "range.spock", "bounded", "holds"),
      (6, "duties.spock", "repeated", "holds"),
      (6, "duties.spock", "impossible", "unsupported temporal violation"),
      (8, "paths.spock", "three", "holds"),
      (8, "paths.spock", "reversed", "holds"),
      (8, "paths.spock", "unreachable", "unsupported not all starts"),
      (9, "duties.spock", "mapped", "holds"),
      (9, "duties.spock", "unfair", "fairness_false")] do
    let raw ← IO.FS.readFile (file ++ ".json")
    let g ← IO.ofExcept (Lean.Json.parse raw >>= Surface.decodeGraph)
    let src ← IO.FS.readBinFile file
    let request : RequestBytes := ⟨v, "test", file, [⟨file, src, "fixture"⟩], raw.toUTF8,
      m, .plain, ⟨10000, 10000, 67108864, 30000⟩⟩
    let actual := match Joint.runChecked request g with
      | .ok d => match d.decision.finding with
        | .holds => "holds"
        | .refuted e omitted =>
          if e.clause == 0 && omitted.isEmpty && e.path.stem.isEmpty && e.path.tail.isEmpty &&
              e.path.head.same (.con 0 [.int 0]) then "fairness_false" else "unexpected lasso"
      | .error why => describe why
    IO.println s!"LIST {m} expected {expected}, got {actual}"
    unless actual == expected do passed := false
  unless passed do throw (IO.userError "wrong listing result")

private def point (i : Int) : V := .con 0 [.int i]

private def expectLoop (req : RequestBytes) (g : Surface.Graph) (model : String)
    (strengths : List Bool) (clause : Nat) (states : List Int) (back : Nat)
    (expected : List SourceDraft.Setting := []) : IO FairViolation.Evidence := do
  let .ok x := Joint.runChecked { req with model } g | throw (IO.userError s!"no result for {model}")
  let .refuted e omitted := x.decision.finding | throw (IO.userError s!"false hold for {model}")
  unless e.clause == clause && e.target.map (·.strong) == strengths && omitted == expected &&
      e.path.stem.length == back && alike e.path.states (states.map point) do
    throw (IO.userError s!"wrong clause, projection or path for {model}")
  let .ok r := NativeFair.read g model | throw (IO.userError s!"reader {model}")
  unless x.decision.keys = r.time.standings.map Prod.fst ∧ x.decision.maps = [e.binding] ∧
      x.decision.source = e.source ∧ x.decision.target = e.target do
    throw (IO.userError s!"changed duties for {model}")
  let .ok () := FairViolation.check r e | throw (IO.userError s!"failed replay for {model}")
  IO.println s!"FAIR {model} clause {clause} path {states} back {back}"
  return e

private def refutations : IO Unit := do
  let file := "fairloop.spock"
  let raw ← IO.FS.readFile (file ++ ".json")
  let g ← IO.ofExcept (Lean.Json.parse raw >>= Surface.decodeGraph)
  let src ← IO.FS.readBinFile file
  let req : RequestBytes := ⟨9, "fixture", file, [⟨file, src, "fixture"⟩], raw.toUTF8,
    "alternating", .plain, ⟨10000, 10000, 67108864, 30000⟩⟩
  for model in ["progresses", "weak_target"] do
    let .ok x := Joint.runChecked { req with model } g | throw (IO.userError s!"no proof for {model}")
    let .holds := x.decision.finding | throw (IO.userError s!"false refutation for {model}")
    IO.println s!"FAIR {model} holds"
  let e ← expectLoop req g "alternating" [false] 0 [0, 1] 0
  let w ← expectLoop req g "strong_target" [false, true] 1 [0, 1] 0
  let d ← expectLoop req g "delayed" [false] 0 [3, 0, 1] 1
  let _ ← expectLoop req g "additional" [false, true] 1 [0, 1] 0 [("fairness", 2), ("properties", 6)]
  let _ ← expectLoop req g "stationary" [false] 0 [0] 0
  let _ ← expectLoop req g "two_starts" [false] 0 [0] 0
  let b ← expectLoop req g "bound_target" [true, true] 1 [0, 1] 0
  let [taken, missed] := b.target | throw (IO.userError "expected two instances")
  unless taken.at_ = missed.at_ ∧ missed.at_.index = 0 ∧ missed.names = ["dest"] ∧
      taken.values = [.int 0] ∧ missed.values = [.int 2] do
    throw (IO.userError "written clause confused with expanded instance")
  let .ok bound := NativeFair.read g "bound_target" | throw (IO.userError "bound model")
  let .error .clauses := FairViolation.check bound { b with broken := taken }
    | throw (IO.userError "exchanged binder value")
  let .error .fairProof := FairViolation.check bound { b with clause := 0, broken := taken }
    | throw (IO.userError "closing edge takes the first instance")
  let .error (.unsupported "no fair proof") := Joint.run req g
    | throw (IO.userError "holds-only consumer received a refutation")
  let .ok r := NativeFair.read g "alternating" | throw (IO.userError "model")
  -- At zero, the target action is starved but the source must also move.
  let idle : Loop V := ⟨[], .con 0 [.int 0], []⟩
  let .error .fairProof := FairViolation.check r { e with path := idle }
    | throw (IO.userError "source-unfair stutter")
  let .error .binding := FairViolation.check r { e with binding := { e.binding with mapPath := ["State", "same"] } }
    | throw (IO.userError "wrong map")
  let .error .binding := FairViolation.check r { e with binding := { e.binding with
      slot := { e.binding.slot with index := e.binding.slot.index + 1 } } }
    | throw (IO.userError "wrong slot")
  let .error .scope := FairViolation.check r { e with source := [] }
    | throw (IO.userError "lost source fairness")
  let .ok other := NativeFair.read g "strong_target" | throw (IO.userError "target")
  let some first := w.target[0]? | throw (IO.userError "missing clause 0")
  let .error .fairProof := FairViolation.check other { w with clause := 0, broken := first }
    | throw (IO.userError "clause 0 is taken")
  let .error .clauses := FairViolation.check other { w with broken := first }
    | throw (IO.userError "wrong clause label")
  let .ok weak := NativeFair.read g "weak_target" | throw (IO.userError "weak target")
  let .error .binding := FairViolation.check weak w | throw (IO.userError "foreign request")
  let changed := { w.broken with strong := false }
  let .error .scope := FairViolation.check other { w with target := [first, changed], broken := changed }
    | throw (IO.userError "changed target strength")
  let .error .clauses := FairViolation.check other { w with clause := w.target.length }
    | throw (IO.userError "clause past end")
  let .ok late := NativeFair.read g "delayed" | throw (IO.userError "delayed model")
  let .error .fairProof := FairViolation.check late { d with path := e.path }
    | throw (IO.userError "missing initial state")
  let .error .fairProof := FairViolation.check late { d with path := ⟨[point 3, point 1], point 0, [point 1]⟩ }
    | throw (IO.userError "invented edge")
  let .error .fairProof := FairViolation.check late { d with path := ⟨[], point 3, [point 0, point 1]⟩ }
    | throw (IO.userError "wrong return to 3")
  IO.println "PASS unfair source, binding, labels, target strength, start, edge and return"

  for (model, why) in [("trapped", "no fair proof"), ("wrong_step", "no fair proof"),
      ("bad_state", "closure"), ("bad_property", "no temporal proof")] do
    let .error (.unsupported reason) := Joint.runChecked { req with model } g
      | throw (IO.userError s!"expected refusal for {model}")
    unless reason == why do throw (IO.userError s!"{model} expected {why}, got {reason}")
    IO.println s!"FAIR {model} refused {reason}"
  let .error (.exhausted "states") := Joint.runChecked { req with limits := { req.limits with maxStates := 1 } } g
    | throw (IO.userError "incomplete reach")
  -- No raw successor consumes a step here. The closing stutter still costs
  -- one in the witness, and the binding must fit even on a one-state graph.
  let still := { req with model := "stationary" }
  let .error (.exhausted "steps") := Joint.runChecked { still with limits := { req.limits with maxSteps := 0 } } g
    | throw (IO.userError "free closing edge")
  let .error (.exhausted "proposal bytes") :=
      Joint.runChecked { still with limits := { req.limits with budget := 64 } } g
    | throw (IO.userError "unmetered binding")
  let .error (.exhausted "entries") := DutyJoin.Write.fits { req.limits with maxStates := 1 }
      (DutyJoin.Write.counterexample e)
    | throw (IO.userError "overlong lasso")
  IO.println "PASS reach, step, byte and lasso bounds"

#eval refutations

#eval listings
#eval branchControls
#eval controls
#eval comparePlans
end F0.V11.Compiled.JoinControls
