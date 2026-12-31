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
      ``NativeFair.read, ``NativeFair.check, ``NativeFair.check_sound] do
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
      (9, "duties.spock", "unfair", "unsupported no fair proof")] do
    let raw ← IO.FS.readFile (file ++ ".json")
    let g ← IO.ofExcept (Lean.Json.parse raw >>= Surface.decodeGraph)
    let src ← IO.FS.readBinFile file
    let request : RequestBytes := ⟨v, "test", file, [⟨file, src, "fixture"⟩], raw.toUTF8,
      m, .plain, ⟨10000, 10000, 67108864, 30000⟩⟩
    let actual := match Joint.run request g with
      | .ok _ => "holds"
      | .error why => describe why
    IO.println s!"LIST {m} expected {expected}, got {actual}"
    unless actual == expected do passed := false
  unless passed do throw (IO.userError "wrong listing result")

#eval listings
#eval branchControls
#eval controls
#eval comparePlans
end F0.V11.Compiled.JoinControls
