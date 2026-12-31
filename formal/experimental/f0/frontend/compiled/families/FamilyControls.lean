import FamilyAdapters
import Lean.Util.CollectAxioms

namespace F0.V11.Compiled.Families.Controls

set_option Elab.async false
set_option maxRecDepth 65536
set_option maxHeartbeats 8000000

open Lean in
run_cmd do
  for root in [``Routing.route_sound, ``Temporal.checkTemporalHold_sound,
      ``Temporal.checkTemporalLoop_sound, ``checkBehavior_sound, ``checkBranch_sound,
      ``PastMemo.checkPast_sound] do
    let axs ← collectAxioms root
    unless axs.all (fun ax => [``propext, ``Classical.choice, ``Quot.sound].contains ax) do
      throwError "unexpected axioms {root} {axs.toList}"
    logInfo m!"ROOT {root} {axs.toList}"

-- Single replacement point for the shared frontier on the joint base.
def cover (c : RefineContext) : Except String Cover :=
  match Search.exploreR c 4096 with
  | .closed vs => .ok (build vs, vs)
  | .gap why => .error ("gap " ++ why)
  | .large n => .error s!"state limit {n}"
  | .state .. => .error "state failure"
  | .property .. => .error "step failure"
  | .refinement .. => .error "refinement failure"
  | .hidden .. => .error "hidden failure"

structure Request where
  g : Surface.Graph
  model : String

def load (file model : String) : IO Request := do
  let raw ← IO.FS.readFile ("graphs/" ++ file ++ ".json")
  let g ← IO.ofExcept (Lean.Json.parse raw >>= Surface.decodeGraph)
  unless g.entry == file && g.files.map (·.path) == [file] &&
      g.models.contains model && g.lowered.lookup model == some none do
    throw (IO.userError s!"export mismatch {file} {model}")
  return ⟨g, model⟩

structure Sample where
  req : Request
  kind : Kind
  bytes : ByteArray

def expectRefusal (label : String) (r : Request) (b : ByteArray) (why : Option String := none) :
    IO Unit := do
  match replayBytes r.g r.model b with
  | .error reason =>
    if let some expected := why then
      unless reason == expected do throw (IO.userError s!"{label} expected {expected}, got {reason}")
    IO.println s!"NEG {label} {r.model} refused {reason}"
  | .ok answer => throw (IO.userError s!"WRONG {label} {r.model} accepted {repr answer}")

-- Expected exits and historic statement families are read by this
-- comparison alone. A checker refusal can never satisfy a negative case.
def runSide (id prior file model code outcome : String) : IO (Option Sample) := do
  let want : Answer ← match code, outcome with
    | "0", "ok" => pure Answer.holds
    | "1", "property" | "1", "step_property" => pure Answer.refuted
    | _, _ => throw (IO.userError s!"unknown stock result {code} {outcome}")
  let r ← load file model
  let label := s!"{id} {model} stock={code}/{outcome} prior={prior}"
  let start ← IO.monoMsNow
  let target := selectTarget r.g model
  let .ok t := target | do
    let .error why := target | throw (IO.userError "unstable selection")
    IO.println s!"SIDE {label} REFUSED route {why}"
    return none
  let ready ← IO.monoMsNow
  let label := s!"{label} selected={t.kind.name}"
  let found := cover t.base
  let .ok closed := found | do
    let .error why := found | throw (IO.userError "unstable cover")
    IO.println s!"SIDE {label} REFUSED cover {why}"
    return none
  let seen ← IO.monoMsNow
  let result := produce closed t
  let .ok bytes := result | do
    let .error why := result | throw (IO.userError "unstable producer")
    IO.println s!"SIDE {label} REFUSED producer {why}"
    return none
  let encoded ← IO.monoMsNow
  let actual := replayBytes r.g model bytes
  let done ← IO.monoMsNow
  let detail := s!"{label} states={closed.2.length} bytes={bytes.size} route_ms={ready-start} cover_ms={seen-ready} produce_ms={encoded-seen} check_ms={done-encoded}"
  match actual with
  | .error why =>
    IO.println s!"SIDE {detail} REFUSED check {why}"
    return none
  | .ok got =>
    if got != want then throw (IO.userError s!"WRONG {detail} got {repr got}")
    IO.println s!"SIDE {detail} RIGHT {repr got}"
    return some ⟨r, t.kind, bytes⟩

def run : IO Unit := do
  let rows := (← IO.FS.readFile "expected.tsv").trimAscii.toString.splitOn "\n"
  let mut samples : List Sample := []
  let mut right := 0
  for row in rows do
    let [id, prior, f, m, code, out, f', m', code', out'] := row.splitOn "\t"
      | throw (IO.userError "malformed inventory row")
    let good ← runSide id prior f m code out
    let bad ← runSide id prior f' m' code' out'
    match good, bad with
    | some a, some b =>
      IO.println s!"PAIR {id} RIGHT {a.kind.name}/{b.kind.name}"
      right := right + 1
      if samples.length < 4 then
        unless a.kind == b.kind && a.kind.name == prior && !samples.any (·.kind == a.kind) do
          throw (IO.userError s!"checkpoint dispatch {id}")
        expectRefusal "other-model" a.req b.bytes
        expectRefusal "other-model" b.req a.bytes
        for x in [a, b] do
          expectRefusal "cut" x.req (x.bytes.extract 0 (x.bytes.size - 1)) (some "truncated")
        for x in samples do
          expectRefusal "other-family" x.req a.bytes (some "family")
          expectRefusal "other-family" a.req x.bytes (some "family")
        samples := a :: samples
        if samples.length == 4 then IO.println "CHECKPOINT four families"
    | _, _ =>
      IO.println s!"PAIR {id} REFUSED"
      if samples.length < 4 then throw (IO.userError s!"checkpoint refusal {id}")
  IO.println s!"MEASUREMENT right={right} refused={rows.length-right} wrong=0 pairs={rows.length}"

#eval run

end F0.V11.Compiled.Families.Controls
