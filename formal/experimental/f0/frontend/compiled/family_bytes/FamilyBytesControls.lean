import ProposeFamily
import CheckFilteredBytes
import Surface.Json
import Lean.Elab.Command
import Lean.Elab.GuardMsgs
import Lean.Util.CollectAxioms

namespace F0.V11.Compiled.Family.Tests

set_option Elab.async false
set_option maxRecDepth 65536
set_option maxHeartbeats 8000000

-- This module imports the checker. A checked reply should be the only
-- way for an ordinary client to obtain a value of this type.
#check_failure F0.V11.Compiled.Family.reply
#check_failure F0.V11.Compiled.FamilyReply.mk
#guard_msgs (drop info) in
#check_failure (fun (_x : FamilyReply) => ({ _x with finding := .holds } : FamilyReply))
#guard_msgs (drop info) in
#check_failure (fun (_x : FamilyReply) =>
    (⟨_x.schemaVersion, _x.requestId, _x.model, _x.statement, _x.scope, _x.labels, _x.duties,
      _x.place, _x.description, .holds⟩ : FamilyReply))

open Lean in
run_cmd do
  logInfo "SEALED no public builder, named or anonymous constructor, or record update"
  for root in [``checkFamilyBytes, ``Read.decode, ``Read.measured, ``deriveRoute, ``verify, ``Target.description,
      ``FamilyReply.failedSlot, ``FamilyReply.expanded, ``FamilyResult, ``Supports.exclusive, ``checkFamilyBytes_sound,
      ``checkFamilyBytes_exclusive, ``checkFilteredBytes_sound, ``checkBytes_sound] do
    let axs ← collectAxioms root
    unless axs.all (fun ax => [``propext, ``Classical.choice, ``Quot.sound].contains ax) do
      throwError "unexpected dependency {root} {axs.toList}"
    logInfo m!"ROOT {root} {axs.toList}"

def describe : Reason → String
  | .invalid s => "invalid " ++ s
  | .unsupported s => "unsupported " ++ s
  | .exhausted s => "exhausted " ++ s

structure Sample where
  r : RequestBytes
  g : Surface.Graph
  b : ByteArray
  o : FamilyReply

def request (file m : String) : IO (RequestBytes × Surface.Graph) := do
  let src ← IO.FS.readBinFile ("inputs/" ++ file)
  let raw ← IO.FS.readFile ("graphs/" ++ file ++ ".json")
  let g ← IO.ofExcept (Lean.Json.parse raw >>= Surface.decodeGraph)
  let receipt ← IO.FS.readFile ("ids/" ++ file ++ "/" ++ m)
  let [sha, rid] := receipt.trimAscii.toString.splitOn " " | throw (IO.userError "digest")
  unless sha.length == 64 && rid.length == 64 && g.entry == file &&
      g.files.map (·.path) == [file] && g.models.contains m && g.lowered.lookup m == some none do
    throw (IO.userError s!"export {file} {m} lower={repr (g.lowered.lookup m)}")
  return (⟨3, rid, file, [⟨file, src, sha⟩], raw.toUTF8, m, .plain,
    ⟨100000, 100000, 67108864, 30000⟩⟩, g)

-- Repeat only the codecs at the exact byte bound. Both must charge the
-- same octets and list spines. No additional search is run.
def meter (r : RequestBytes) (g : Surface.Graph) (b : ByteArray) : IO Nat := do
  let d ← IO.ofExcept (deriveRoute g r.model)
  let exactSize := { r with limits := { r.limits with budget := b.size } }
  let (e, readCost) ← IO.ofExcept (Read.measured exactSize d b)
  let (encoded, written) ← IO.ofExcept ((Write.measured exactSize d e).mapError describe)
  unless encoded == b && readCost == written && b.size ≤ written && written ≤ 3 * b.size do
    throw (IO.userError s!"meter {r.model} bytes={b.size} read={readCost} wrote={written}")
  if d.target.kind == .behavior then
    -- Failure must occur even if the body alone could fit. Includes tag,
    -- property position and index for all three Behavior variants.
    let short := { r with limits := { r.limits with budget := b.size - 1 } }
    let .error (.exhausted "proposal bytes") := Write.encode short d e
      | throw (IO.userError "writer omitted framing")
    let .error (.exhausted "proposal bytes") := checkFamilyBytes short g b
      | throw (IO.userError "reader omitted framing")
    let some tag := b.data[0]? | throw (IO.userError "missing tag")
    IO.println s!"BOUND {r.model} tag={tag} exact={b.size} short=exhausted"
  return written

def side (id kind file m code outcome : String) : IO Sample := do
  let (r, g) ← request file m
  let start ← IO.monoMsNow
  let b ← IO.ofExcept ((proposeFamily r g).mapError (fun e => s!"producer {id} {m} {describe e}"))
  let encoded ← IO.monoMsNow
  let o ← IO.ofExcept ((checkFamilyBytes r g b).mapError (fun e => s!"checker {id} {m} {describe e}"))
  let done ← IO.monoMsNow
  let want ← match code, outcome with
    | "0", "ok" => pure true
    | "1", "property" | "1", "step_property" => pure false
    | _, _ => throw (IO.userError "stock")
  let holds ← match o.finding with
    | .holds => pure true
    | .start _ => pure false
    | .path vs => do
      if vs.isEmpty then throw (IO.userError "empty path")
      pure false
    | .loop vs back => do
      if back ≥ vs.length then throw (IO.userError "return index")
      pure false
  let family := match o.description with
    | .temporal _ => "Temporal"
    | .behavior _ => "Behavior"
    | .branch _ => "Branch"
    | .past _ _ => "Past"
  if let some ls := o.expanded then
    if id == "fairness.bound" && ls.model.length != (if want then 2 else 1) then
      throw (IO.userError "wrong expansion")
    if id == "fairness.changes" && ls.views.length != 1 then
      throw (IO.userError "wrong views")
  unless family == kind && holds == want && o.requestId == r.requestId && o.model == m && o.schemaVersion == 3 &&
      o.statement == kind ++ "StatementV11.Claim" && !o.duties.isEmpty &&
      o.expanded.isSome == (kind == "Behavior") &&
      o.labels.any (fun x => x.key == "properties" && x.position == o.place.position &&
        x.methods.length == 1 && o.place.index == 0) &&
      o.failedSlot == (if holds then none else some 0) do
    throw (IO.userError s!"WRONG {id} {m}")
  let cost ← meter r g b
  let line := if id == "probe" then "PROBE" else "SIDE"
  IO.println s!"{line} {id} {m} {code}/{outcome} {kind} RIGHT bytes={b.size} propose_ms={encoded-start} check_ms={done-encoded} units={cost}"
  return ⟨r, g, b, o⟩

def refuse (name reason : String) (s : Sample) (b : ByteArray) (r : Option RequestBytes := none) :
    IO Unit := do
  match checkFamilyBytes (r.getD s.r) s.g b with
  | .ok _ => throw (IO.userError s!"WRONG {name} accepted")
  | .error why =>
    unless describe why == reason do throw (IO.userError s!"{name} expected {reason}, got {describe why}")
    IO.println s!"NEG {name} {reason}"

def negatives (a b : Sample) : IO Unit := do
  for v in [1, 2] do
    refuse s!"v{v}" "unsupported version" a a.b (some { a.r with schemaVersion := v })
  let legacy ← IO.ofExcept ((encodeEvidence (.tree .leaf)).mapError describe)
  let .refused (.unsupported "version") := checkBytes a.r a.g legacy
    | throw (IO.userError "v1 accepted v3 or wrong reason")
  IO.println "NEG v3-in-v1 unsupported version"
  let .error (.unsupported "version") := checkFilteredBytes a.r a.g legacy
    | throw (IO.userError "v2 accepted v3 or wrong reason")
  IO.println "NEG v3-in-v2 unsupported version"
  refuse "graph-entry" "invalid graph identity" a a.b (some { a.r with entry := "other.spock" })
  refuse "graph-paths" "invalid graph identity" a a.b (some { a.r with files := [] })
  refuse "noncanonical" "invalid noncanonical" a (a.b.extract 0 1 ++ ⟨#[128, 0]⟩)
  refuse "cut" "invalid truncated" b (b.b.extract 0 (b.b.size - 1))
  refuse "extra" "invalid trailing" a (a.b.push 0)
  refuse "other-model" "invalid model" a b.b
  refuse "return" "invalid return index" b ((b.b.extract 0 (b.b.size - 1)).push 120)
  refuse "budget" "exhausted proposal bytes" a a.b
    (some { a.r with limits := { a.r.limits with budget := a.b.size - 1 } })
  refuse "tree" "exhausted states" a a.b
    (some { a.r with limits := { a.r.limits with maxStates := 1 } })
  refuse "trail" "exhausted entries" b b.b
    (some { b.r with limits := { b.r.limits with maxSteps := 1 } })
  refuse "continuation" "exhausted entries" a a.b
    (some { a.r with limits := { a.r.limits with maxSteps := 0 } })
  let d ← IO.ofExcept (deriveRoute a.g a.r.model)
  let e ← IO.ofExcept (Read.decode a.r d a.b)
  let reframe := fun r plan => IO.ofExcept ((Write.encode r plan e).mapError describe)
  let wrong := String.ofList (List.replicate 64 '0')
  refuse "hash" "invalid request hash" a (← reframe { a.r with requestId := wrong } d)
  let x :: y :: rest := d.labels | throw (IO.userError "missing duties")
  unless x.key == "init" && y.key == "next" && x.methods == ["State::init"] &&
      y.methods == ["State::toggle"] && d.place.position == 3 do
    throw (IO.userError s!"unexpected canonical labels {x.key} {x.methods} {y.key} {y.methods}")
  refuse "missing-duty" "invalid duties" a (← reframe a.r { d with labels := y :: rest })
  let changed := fun z => reframe a.r { d with labels := z :: y :: rest }
  refuse "order" "invalid duties" a (← reframe a.r { d with labels := y :: x :: rest })
  refuse "position" "invalid position" a (← changed { x with position := x.position + 1 })
  refuse "method-count" "invalid methods" a (← changed { x with methods := [] })
  refuse "method" "invalid method" a (← changed { x with methods := ["State::jump"] })
  refuse "occurrence" "invalid occurrence" a
    (← reframe a.r { d with place := { d.place with index := 1 } })
  refuse "digits" "exhausted integer width" a (a.b.extract 0 1 ++ ⟨Array.replicate 37 128⟩)
  -- A one-state Boolean loop occupies three octets after the binding.
  let probe ← IO.ofExcept ((Write.encode a.r d (.loop ⟨[], .bool true, []⟩)).mapError describe)
  let header : ByteArray := ⟨#[1]⟩ ++ probe.extract 1 (probe.size - 3)
  refuse "depth" "exhausted tree depth" a (header ++ ⟨Array.replicate 64 1⟩)
  refuse "wrong-tag" "invalid family tag" a ⟨#[255]⟩
  let .loop vs back := b.o.finding | throw (IO.userError "loop expected")
  unless decide (vs = [.con 0 [.int 0], .con 0 [.int 2]]) && back == 0 do throw (IO.userError "wrong lasso")

def large : IO Unit := do
  let s ← side "cycle" "Branch" "cycle.spock" "cycle" "0" "ok"
  let d ← IO.ofExcept (deriveRoute s.g s.r.model)
  let .branch t _ .holds ← IO.ofExcept (Read.decode s.r d s.b)
    | throw (IO.userError "large payload")
  unless t.count == 10000 && s.b.size > 65536 do throw (IO.userError "small cover")
  refuse "old-cap" "exhausted proposal bytes" s s.b
    (some { s.r with limits := { s.r.limits with budget := 65536 } })
  IO.println s!"LARGE states={t.count} bytes={s.b.size}"

def early : IO Unit := do
  let (r, g) ← request "probe.spock" "past_empty"
  let tiny := { r with limits := { r.limits with maxStates := 0 } }
  let target := match selectTarget g r.model with
    | .ok t => t.kind.name
    | .error why => why
  let producer := match proposeFamily tiny g with
    | .error why => describe why
    | .ok _ => "produced"
  let checker := match checkFamilyBytes r g ByteArray.empty with
    | .error why => describe why
    | .ok _ => "accepted"
  IO.println s!"EMPTY target={target} producer={producer} checker={checker}"
  unless target == "fairness" && producer == "unsupported fairness" &&
      checker == "unsupported fairness" do throw (IO.userError "expected empty fairness refusal before cover")
  IO.println "NEG empty-past unsupported fairness"

-- Give the checker the destination's exact binding and only the other
-- model's typed evidence. Rejection must now come from semantic replay.
def rebound (dst src : Sample) (reason : String) : IO Unit := do
  let fromPlan ← IO.ofExcept (deriveRoute src.g src.r.model)
  let toPlan ← IO.ofExcept (deriveRoute dst.g dst.r.model)
  let e ← IO.ofExcept (Read.decode src.r fromPlan src.b)
  let b ← IO.ofExcept ((Write.encode dst.r toPlan e).mapError describe)
  refuse s!"rebound-{src.r.model}-to-{dst.r.model}" ("invalid " ++ reason) dst b

def siblings (kind : String) (a b : Sample) : IO Unit := do
  let (whyA, whyB) ← match kind with
    | "Temporal" => pure ("edge", "closure")
    | "Behavior" => pure (reprStr BehaviorError.edge, reprStr BehaviorError.closure)
    | "Branch" => pure (reprStr BranchError.closure, reprStr BranchError.closure)
    | "Past" => pure (reprStr PastMemo.Reason.edge, reprStr PastMemo.Reason.closure)
    | _ => throw (IO.userError "unknown family")
  rebound a b whyA
  rebound b a whyB

def cross (targets : List Sample) (source : Sample) : IO Unit := do
  let mut n := 0
  for dst in targets do
    if dst.o.statement != source.o.statement then
      let name := s!"{source.r.model}-to-{dst.r.model}"
      refuse ("foreign-" ++ name) "invalid family" dst source.b
      refuse ("tag-only-" ++ name) "invalid family" dst (source.b.extract 0 1)
      n := n + 1
  unless n == 3 do throw (IO.userError "missing foreign family")

def routes : IO Unit := do
  for (m, reason) in [("simple", "state route"), ("steps_only", "step route"),
      ("zero_props", "property count"), ("many_props", "property count"),
      ("mixed_state", "mixed duties"), ("mixed_edge", "mixed duties"),
      ("mixed_ref", "route " ++ reprStr Routing.Problem.pending)] do
    let (r, g) ← request "probe.spock" m
    let .error (.unsupported why) := checkFamilyBytes r g ByteArray.empty
      | throw (IO.userError s!"missing route refusal {m}")
    unless why == reason do throw (IO.userError s!"{m} expected {reason}, got {why}")
    IO.println s!"NEG route-{m} unsupported {why}"
  for (file, m, key) in [("probe.spock", "mixed_step", "step_properties"),
      ("probe.spock", "expected_prop", "expect"), ("probe.spock", "induction", "inductive"),
      ("ci/language_pairs/first/symmetric.spock", "symmetric_ok", "symmetry"),
      ("ci/language_pairs/last/rank.spock", "ranked_ok", "rankings")] do
    let (r, g) ← request file m
    let .error (.unsupported why) := checkFamilyBytes r g ByteArray.empty
      | throw (IO.userError s!"missing omission refusal {m}")
    unless why.startsWith "omissions " && why.contains key && why.contains "properties" do
      throw (IO.userError s!"{m} expected omission {key}, got {why}")
    IO.println s!"NEG route-{m} unsupported {why}"

-- Deliberately tiny claims. These must fail in the byte reader before
-- a checker can expand the product or replay a history.
def guarded (name reason : String) (s : Sample) (d : FamilyPlan) (e : Payload) : IO Unit := do
  let b ← IO.ofExcept ((Write.encode s.r d e).mapError describe)
  unless b.size < 1024 do throw (IO.userError "oversize resource control")
  let .error why := Read.decode s.r d b | throw (IO.userError s!"late refusal {name}")
  unless why == reason do throw (IO.userError s!"{name} expected {reason}, got {why}")
  IO.println s!"EARLY {name} bytes={b.size}"
  refuse name (describe (readReason reason)) s b

def productChecks (s : Sample) : IO Unit := do
  let d ← IO.ofExcept (deriveRoute s.g s.r.model)
  let e ← IO.ofExcept (Read.decode s.r d s.b)
  let (t, p, ctx, wrap) ← match d.target, e with
    | .temporal c, .proof t p => pure (t, p, c, Payload.proof)
    | .behavior c, .behavior (.holds t (.whole p)) =>
      pure (t, p, c.temporal, fun tree cert => Payload.behavior (.holds tree (.whole cert)))
    | _, _ => throw (IO.userError "expected whole product")
  let some j := ctx.at_ d.place | throw (IO.userError "missing product question")
  let width := (ctx.product j).bodies.length
  unless width > 0 && width ≤ 4 do throw (IO.userError s!"unexpected width {width}")
  let some v := ctx.base.starts.head? | throw (IO.userError "no start")
  let bits := List.replicate width false
  let bucket := fun xs => wrap t { p with nodes := .node .leaf v xs .leaf }
  let reject := fun name => guarded (s.r.model ++ "-" ++ name)
  reject "duplicate" "duplicate row" s d (bucket [(bits, 0), (bits, 1)])
  reject "excess" "entries" s d (bucket (List.replicate (2^width + 1) (bits, 0)))
  reject "width" "product width" s d (bucket [([], 0)])
  let repeated : Nodes := .node .leaf v [] (.node .leaf v [] .leaf)
  reject "order" "product order" s d (wrap t { p with nodes := repeated })
  reject "count" "product states" s d (wrap .leaf p)

def mutate (s : Sample) : IO Unit := do
  let d ← IO.ofExcept (deriveRoute s.g s.r.model)
  let e ← IO.ofExcept (Read.decode s.r d s.b)
  let reject := fun name why e => do
    let b ← IO.ofExcept ((Write.encode s.r d e).mapError describe)
    refuse name ("invalid " ++ why) s b
  match e with
  | .behavior (.refuted l (some _)) =>
    reject "missing-view" (reprStr BehaviorError.missingCover) (.behavior (.refuted l none))
  | .branch t x .holds =>
    reject "false-start" (reprStr BranchError.witness) (.branch t x (.start (.bool true)))
  | .past (.loop l _) =>
    if s.r.model == "seen_before_bad" then
      reject "first-state" (reprStr PastMemo.Reason.noMiss) (.past (.loop l ⟨0, 0⟩))
      guarded "memo-at" "offsets" s d (.past (.loop l ⟨100000, 0⟩))
    else
      guarded "deadline-far" "offsets" s d (.past (.loop l ⟨0, 100000⟩))
      guarded "step-offset" "offsets" s d (.past (.loop l ⟨1, 100000⟩))
  | _ => throw (IO.userError "missing forgery target")

def probes : IO Unit := do
  early
  let _ ← side "probe" "Past" "probe.spock" "past_plain" "0" "ok"
  let a ← side "probe" "Temporal" "probe.spock" "reaches" "0" "ok"
  let b ← side "probe" "Temporal" "probe.spock" "misses" "1" "property"
  unless a.r.graphBytes == b.r.graphBytes && a.o.place == b.o.place &&
      a.o.labels.filter (·.key != "properties") == b.o.labels.filter (·.key != "properties") &&
      a.o.labels != b.o.labels do throw (IO.userError "expected only a property change")
  rebound a b "property"
  rebound b a "product"

def run : IO Unit := do
  probes
  let rows := (← IO.FS.readFile "expected.tsv").trimAscii.toString.splitOn "\n"
  let mut targets : List Sample := []
  let mut sources : List Sample := []
  let mut n := 0
  for row in rows do
    let [id, kind, f, m, code, out, f', m', code', out'] := row.splitOn "\t"
      | throw (IO.userError "malformed inventory")
    let a ← side id kind f m code out
    let b ← side id kind f' m' code' out'
    IO.println s!"PAIR {id} RIGHT"
    if n == 0 then
      negatives a b
      IO.println "CHECKPOINT temporal"
    if n < 4 then
      siblings kind a b
      targets := a :: targets
      sources := a :: b :: sources
    if n < 2 then productChecks a
    if n == 2 then mutate a
    if n == 3 || id == "within.deadline" then mutate b
    if id == "fairness.changes" then
      mutate b
      sources := b :: sources
    n := n + 1
  if n > 1 then
    unless sources.length == 9 do throw (IO.userError "missing sample")
    for s in sources do cross targets s
    large
  routes
  IO.println s!"MEASUREMENT pairs={n} right={2*n} wrong=0"

end F0.V11.Compiled.Family.Tests

def main : IO Unit := F0.V11.Compiled.Family.Tests.run
