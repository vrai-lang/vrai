import CheckBytes
import NativeOdds
import Propose
import ProposeFiltered
import ProposeFamily
import Route
import StepJoin
import TypeJoin
import ComposeFeed
import JointViolation
import NativeRefine
import NativeFiltered
import ExpectDispatch
import Surface.Json
import Std.Data.TreeMap

/-! Experimental v1–11 wire reader. Rust owns the immutable snapshot, digest
computation and process deadline. Only the selected byte checker can authorize a verdict. -/

open Lean (Json)
open F0.V11.Compiled

private def requestCap : Nat := 67108864
private def proposalCap : Nat := 67108864
private def replyCap : Nat := 16777216

private def header (n : Nat) : ByteArray :=
  ⟨#[ (n / 16777216).toUInt8, (n / 65536).toUInt8, (n / 256).toUInt8, n.toUInt8 ]⟩

private def readExact (stream : IO.FS.Stream) (size : Nat) : IO ByteArray := do
  let mut buf := ByteArray.empty
  while buf.size < size do
    let chunk ← stream.read (min 65536 (size - buf.size)).toUSize
    if chunk.isEmpty then break
    buf := buf ++ chunk
  return buf

private def exactKeys (j : Json) (keys : List String) : Except String Unit := do
  let obj ← j.getObj?
  unless obj.toList.length == keys.length && keys.all (fun k => obj.contains k) do
    throw "unexpected or missing field"

private def digest (s : String) : Bool :=
  s.utf8ByteSize == 64 && s.toList.all fun c =>
    c.isDigit || ('a' ≤ c && c ≤ 'f')

-- Require standard padded base64, including zero unused bits.
private def decodeBytes (s : String) : Except String ByteArray := do
  let mut bytes := ByteArray.empty
  let mut bits := 0
  let mut pending := 0
  let mut pad := 0
  for c in s.toUTF8 do
    let n := c.toNat
    if n == 61 then
      pad := pad + 1
      continue
    if pad != 0 then throw "interior base64 padding"
    let d := if 65 ≤ n && n ≤ 90 then n - 65
             else if 97 ≤ n && n ≤ 122 then n - 71
             else if 48 ≤ n && n ≤ 57 then n + 4
             else if n == 43 then 62 else if n == 47 then 63 else 64
    if d == 64 then throw "invalid base64 character"
    pending := pending * 64 + d
    bits := bits + 6
    if bits ≥ 8 then
      bits := bits - 8
      bytes := bytes.push (pending / 2 ^ bits).toUInt8
      pending := pending % (2 ^ bits)
  unless s.utf8ByteSize % 4 == 0 && pad ≤ 2 && bits == 2 * pad && pending == 0 do
    throw "invalid base64 padding"
  return bytes

-- Json.parse rejects duplicate keys. Reject exponent and decimal syntax before
-- it normalizes numbers such as 1e0 to a natural. The graph uses integers too.
private def integerSyntax (s : String) : Bool := Id.run do
  let mut quoted := false
  let mut escaped := false
  let mut digit := false
  for c in s do
    if escaped then escaped := false
    else if quoted && c == '\\' then escaped := true
    else if c == '"' then quoted := !quoted
    else if !quoted && digit && (c == '.' || c == 'e' || c == 'E') then return false
    digit := !quoted && c.isDigit
  return true

-- Keep the exact UTF-8 graph slice. Reprinting the parsed graph can change
-- key order or escaping, which would change the input of FaithfulExport.
section
open Std.Internal.Parsec Std.Internal.Parsec.String

private def offsetBytes : Parser Nat := fun it => .success it it.2.offset.byteIdx

private def field : Parser (String × Json × Nat × Nat) := do
  skipChar '"'
  let key ← Lean.Json.Parser.str
  ws
  skipChar ':'
  ws
  let start ← offsetBytes
  let value ← Lean.Json.Parser.anyCore (Lean.Json.Parser.maxDepth - 1)
  return (key, value, start, ← offsetBytes)

private def envelope : Parser (Json × Nat × Nat) := do
  ws
  skipChar '{'
  ws
  let first ← field
  let rest ← Std.Internal.Parsec.many (skipChar ',' *> ws *> field)
  skipChar '}'
  ws
  eof
  let mut fields := Json.mkObj []
  let mut bounds := (0, 0)
  for (key, value, lo, hi) in first :: rest.toList do
    if (fields.getObjVal? key).isOk then fail "duplicate key"
    fields := fields.setObjVal! key value
    if key == "graph" then bounds := (lo, hi)
  return (fields, bounds.1, bounds.2)
end

private def validate (j : Json) (graphBytes : ByteArray) :
    Except String (RequestBytes × Surface.Graph) := do
  exactKeys j ["schema_version", "request_id", "entry", "files", "model", "graph", "options", "limits"]
  let .ok version := (← j.getObjVal? "schema_version").getNat? | throw "wrong schema version"
  unless version == 1 || version == 2 || version == 3 || version == 4 || version == 5 ||
      version == 6 || version == 7 || version == 8 || version == 9 || version == 10 || version == 11 do
    throw "wrong schema version"
  unless digest (← j.getObjValAs? String "request_id") do throw "invalid request id"
  exactKeys (← j.getObjVal? "options") []
  let limits ← j.getObjVal? "limits"
  let keys := ["max_states", "max_steps", "budget", "timeout_ms"]
  exactKeys limits keys
  for key in keys do
    if (← (← limits.getObjVal? key).getNat?) == 0 then throw "nonpositive limit"
  let raw ← j.getObjVal? "graph"
  let g ← Surface.decodeGraph raw
  unless Surface.encGraph g == raw do throw "unexpected graph data"
  let entry ← j.getObjValAs? String "entry"
  let model ← j.getObjValAs? String "model"
  if version == 4 then
    unless g.lowered == [(model, none)] do throw "step lowering mismatch"
    if (← limits.getObjValAs? Nat "timeout_ms") > 30000 then throw "step timeout"
  else
    unless g.lowered.isEmpty do throw "unexpected graph data"
  unless g.entry == entry && g.models.contains model do throw "graph selection mismatch"
  let files ← (← j.getObjVal? "files").getArr?
  unless files.size == g.files.length do throw "graph file count mismatch"
  let mut inputs : Array InputFile := #[]
  let mut paths : Std.TreeMap String Unit := {}
  for file in files, src in g.files do
    exactKeys file ["path", "bytes_sha256", "bytes_b64"]
    let path ← file.getObjValAs? String "path"
    if paths.contains path || path != src.path then throw "graph path mismatch"
    paths := paths.insert path ()
    let sha ← file.getObjValAs? String "bytes_sha256"
    unless digest sha do throw "invalid file digest"
    let bytes ← decodeBytes (← file.getObjValAs? String "bytes_b64")
    if (String.fromUTF8? bytes).isNone then throw "invalid source UTF-8"
    inputs := inputs.push ⟨path, bytes, sha⟩
  unless paths.contains entry do throw "missing entry"
  let limit := fun k => (limits.getObjVal? k).bind Json.getNat?
  let policy : Limits := ⟨← limit "max_states", ← limit "max_steps", ← limit "budget", ← limit "timeout_ms"⟩
  return (⟨version, ← j.getObjValAs? String "request_id", entry, inputs.toList,
      graphBytes, model, .plain, policy⟩, g)

private def dutyJson : Duty → Json
  | .step => .str "step"
  | .range => .str "range"
  | .invariant i => .arr #[.str "invariant", Lean.toJson i]
  | .terminal i => .arr #[.str "terminal", Lean.toJson i]
  | .deadlock => .str "deadlock"

mutual
private def stateJson : F0.V11.V → Json
  | .bool b => .bool b
  | .int i => Lean.toJson i
  | .list xs => .arr (statesJson xs).toArray
  | .con k xs => Json.mkObj [("k", Lean.toJson k), ("a", .arr (statesJson xs).toArray)]
private def statesJson : List F0.V11.V → List Json
  | [] => []
  | x :: xs => stateJson x :: statesJson xs
end

private def failureJson : SourceSem.Failure → String × Json
  | .stepFault => ("step", .null)
  | .deadlock => ("deadlock", .null)
  | .predicateFault i => ("fault", Lean.toJson i)
  | .predicateFalse i => ("false", Lean.toJson i)

private def scopeJson (o : FilteredReply) : Json :=
  let labels := o.labels.map fun ((key, position), method) =>
    Json.mkObj [("key", .str key), ("position", Lean.toJson position), ("method", .str method)]
  Json.mkObj [("kind", .str "full_constrained"), ("filters", .arr labels.toArray)]

private def acceptedJson (scope : Json) (duties : List Duty) (verdict : Verdict) : Json :=
  let fields := [("scope", scope), ("duties", Json.arr (duties.map dutyJson).toArray)]
  match verdict with
  | .safe n => Json.mkObj [("accepted_safe", Json.mkObj (fields ++ [("states", Lean.toJson n)]))]
  | .violation _ f trace =>
    let (name, slot) := failureJson f
    Json.mkObj [("accepted_violation", Json.mkObj (fields ++ [
      ("trace", .arr (trace.map stateJson).toArray), ("failure", .str name), ("slot", slot)]))]

private def refusalJson (why : Reason) : Json :=
  let (kind, msg) := match why with
    | .invalid s => ("invalid", s)
    | .exhausted s => ("exhausted", s)
    | .unsupported s => ("unsupported", s)
  Json.mkObj [("refused", Json.mkObj [("kind", .str kind), ("reason", .str msg)])]

inductive NativeAnswer where
  | plain (o : Reply)
  | filtered (o : FilteredReply)
  | refused (why : Reason)

private def NativeAnswer.exit : NativeAnswer → Nat
  | .plain o => (Decision.accepted o).exit
  | .filtered o => match o.verdict with
    | .safe _ => 0
    | .violation .. => 1
  | .refused _ => 15

private def render (j : Json) (d : NativeAnswer) : ByteArray :=
  let echo := fun k => ((j.getObjValAs? String k).toOption).getD ""
  let (version, rid, model, outcome) := match d with
    | .plain o => (o.schemaVersion, o.requestId, o.model,
        acceptedJson (match o.scope with | .full => .str "full") o.duties o.verdict)
    | .filtered o => (o.schemaVersion, o.requestId, o.model, acceptedJson (scopeJson o) o.duties o.verdict)
    | .refused why =>
      let v := match (j.getObjValAs? Nat "schema_version").toOption with
        | some 11 => 11
        | some 10 => 10
        | some 9 => 9
        | some 8 => 8
        | some 7 => 7
        | some 6 => 6
        | some 5 => 5
        | some 4 => 4
        | some 3 => 3
        | some 2 => 2
        | _ => 1
      (v, echo "request_id", echo "model", refusalJson why)
  let statement := match version with
    | 4 => "StepStatementV11.Claim"
    | 6 => "BehaviorStatementV11.Claim"
    | 7 => "RefineStatementV11.Claim"
    | 8 => "BranchStatementV11.Claim"
    | 9 => "FairRefineStatementV11.Claim"
    | 10 => "NativeFiltered"
    | _ => "SourceStatementV11.Claim"
  -- Early v11 refusals use the same four fields as NativeOdds.dispatch.
  if version == 11 then
    (Json.mkObj [("schema_version", Lean.toJson version), ("request_id", .str rid),
      ("model", .str model), ("outcome", outcome)]).compress.toUTF8
  else
    (Json.mkObj [("schema_version", Lean.toJson version), ("request_id", .str rid),
      ("model", .str model), ("statement", .str statement),
      ("outcome", outcome)]).compress.toUTF8

private def emit (j : Json) (decision : NativeAnswer) : IO UInt32 := do
  let payload := render j decision
  let (d, bytes) := if payload.size ≤ replyCap then (decision, payload) else
    let denied := NativeAnswer.refused (.exhausted "reply too large")
    (denied, render j denied)
  if bytes.size ≤ replyCap then
    let stdout ← IO.getStdout
    stdout.write (header bytes.size)
    stdout.write bytes
    stdout.flush
  return d.exit.toUInt32

-- Only projections of a checked FamilyReply cross the v3 boundary.
-- Keep the physical occurrences, including expanded fairness instances.
private def occurrenceJson (k : F0.V11.Occurrence) : Json :=
  Json.mkObj [("position", Lean.toJson k.position), ("index", Lean.toJson k.index)]

private def labelJson (l : Family.Label) : Json :=
  Json.mkObj [("key", .str l.key), ("position", Lean.toJson l.position),
    ("methods", Lean.toJson l.methods)]

private def instanceJson (i : F0.V11.Instance) : Json :=
  Json.mkObj [("at_", occurrenceJson i.at_), ("strong", .bool i.strong),
    ("names", Lean.toJson i.names), ("values", .arr (i.values.map stateJson).toArray)]

private def partJson : F0.V11.Part → Json
  | .initial => .str "initial"
  | .invariant => .str "invariant"
  | .live => .str "live"

private def descriptionJson : Family.Description → Option Json
  | .temporal parts => some (Json.mkObj [("temporal",
      Json.mkObj [("parts", .arr (parts.map partJson).toArray)])])
  | .behavior ls =>
    let occs := fun (xs : List F0.V11.Occurrence) => Json.arr (xs.map occurrenceJson).toArray
    let lists := Json.mkObj [("asked", occs (ls.asked.map Prod.fst)),
      ("owed", occs (ls.owed.map Prod.fst)), ("model", .arr (ls.model.map instanceJson).toArray),
      ("vacant", occs ls.vacant), ("views", occs ls.views)]
    some (Json.mkObj [("behavior", Json.mkObj [("lists", lists)])])
  | .branch (.unsupported _) =>
    some (Json.mkObj [("branch", Json.mkObj [("asked", .str "unsupported")])])
  | .past (.unsupported _) kind =>
    let k := match kind with
      | .past => Json.str "past"
      | .within n => Json.mkObj [("within", Lean.toJson n)]
    some (Json.mkObj [("past", Json.mkObj [("asked", .str "unsupported"), ("kind", k)])])
  | _ => none

-- The same metadata projection is compared with the Rust plan on exports
-- that cannot produce a verdict, including the fault and stop controls.
def familyMetadata (labels : List Family.Label) (duties : List Duty)
    (place : F0.V11.Occurrence) (description : Family.Description) :
    Option (List (String × Json)) := do
  let desc ← descriptionJson description
  return [("labels", .arr (labels.map labelJson).toArray),
    ("duties", .arr (duties.map dutyJson).toArray),
    ("place", occurrenceJson place), ("description", desc)]

private def renderFamily (o : FamilyReply) : Option (ByteArray × UInt32) := do
  let fields ← familyMetadata o.labels o.duties o.place o.description
  let slot := Lean.toJson o.place.index
  let (finding, code) : Json × UInt32 := match o.finding with
    | .holds => (.str "holds", 0)
    | .start v => (Json.mkObj [("start", Json.mkObj [("slot", slot), ("state", stateJson v)])], 1)
    | .path vs => (Json.mkObj [("path", Json.mkObj [("slot", slot),
        ("states", .arr (vs.map stateJson).toArray)])], 1)
    | .loop vs back => (Json.mkObj [("loop", Json.mkObj [("slot", slot),
        ("path", .arr (vs.map stateJson).toArray), ("back", Lean.toJson back)])], 1)
  let json := Json.mkObj ([("schema_version", Lean.toJson o.schemaVersion),
    ("request_id", .str o.requestId), ("model", .str o.model), ("statement", .str o.statement),
    ("scope", match o.scope with | .full => .str "full"),
    ("finding", finding)] ++ fields)
  return (json.compress.toUTF8, code)

-- A control may lower the cap but cannot widen the transport.
def familyPayload (limit : Nat) (o : FamilyReply) : Except Reason (ByteArray × UInt32) := do
  let some (bytes, code) := renderFamily o | throw (.unsupported "family description")
  if bytes.size > min limit replyCap then throw (.exhausted "reply too large")
  return (bytes, code)

private def emitFamily (j : Json) (o : FamilyReply) : IO UInt32 := do
  match familyPayload replyCap o with
  | .error why => emit j (.refused why)
  | .ok (bytes, code) =>
    let stdout ← IO.getStdout
    stdout.write (header bytes.size)
    stdout.write bytes
    stdout.flush
    return code

/-- Route once, before any proposal. Controls can observe calls and supply
untrusted proposals, but cannot replace a checker or supply a route. -/
private def dispatchSource (selection : Except Routing.Rejection Routing.Selection)
    (r : RequestBytes) (g : Surface.Graph)
    (record : String → IO Unit)
    (plain filtered : RequestBytes → Surface.Graph → Except Reason ByteArray) : IO NativeAnswer := do
  match selection with
  | .error (.reserved _) => return .refused (.unsupported "reserved step properties")
  | .error (.unsupported .mixed) => return .refused (.unsupported "mixed duties")
  | .error (.unsupported _) => return .refused (.unsupported "scope, filters or pending duties")
  | .ok plan =>
    if r.limits.budget > proposalCap then return .refused (.exhausted "proposal budget too large")
    match plan.family with
    | .reservedSteps => return .refused (.unsupported "reserved step properties")
    | .plainV1 =>
      if r.schemaVersion != 1 then return .refused (.invalid "wrong schema version")
      record "produce v1"
      match plain r g with
      | .error why => return .refused why
      | .ok bytes =>
        record "check v1"
        match checkBytes r g bytes with
        | .refused why => return .refused why
        | .accepted o =>
          unless decide (o.duties = plan.duties) && plan.filters.isEmpty do
            return .refused (.invalid "stale scope")
          return .plain o
    | .filtersV2 =>
      if r.schemaVersion != 2 then return .refused (.unsupported "scope, filters or pending duties")
      record "produce v2"
      match filtered r g with
      | .error why => return .refused why
      | .ok bytes =>
        record "check v2"
        match checkFilteredBytes r g bytes with
        | .error why => return .refused why
        | .ok o =>
          unless decide (o.duties = plan.duties) && o.labels == labelsOf plan.filters &&
              o.positions == o.labels.map Prod.fst do
            return .refused (.invalid "stale scope")
          return .filtered o

-- Preserve the source-only interface used by FilteredControls.
def dispatchRequest (r : RequestBytes) (g : Surface.Graph)
    (record : String → IO Unit)
    (plain filtered : RequestBytes → Surface.Graph → Except Reason ByteArray) : IO NativeAnswer :=
  dispatchSource (Routing.route g r.model) r g record plain filtered

-- The frame carries the same AST as Surface.encGraph. Refuse a Random
-- expression even when the native program is used without the Rust preflight.
private def hasDraw : Nat → Json → Bool
  | 0, _ => true
  | n+1, .arr xs => xs.any (hasDraw n)
  | n+1, .obj xs => xs.contains "Random" || xs.toList.any (fun kv => hasDraw n kv.2)
  | _+1, _ => false

/-- Select from the graph before invoking any search. The only injectable
value is an untrusted producer. Each checker independently checks its plan. -/
def dispatchNative (r : RequestBytes) (g : Surface.Graph) (record : String → IO Unit)
    (family : RequestBytes → Surface.Graph → Except Reason ByteArray) :
    IO (Sum NativeAnswer FamilyReply) := do
  let selection := Routing.route g r.model
  -- Keep the legacy dispatchRequest control for v1/v2, but describe
  -- the connected step route accurately on the public program.
  if let .error (.reserved _) := selection then
    return .inl (.refused (.unsupported "step properties require version 4"))
  let .error (.unsupported (.omittedSettings xs)) := selection
    | return .inl (← dispatchSource selection r g record propose proposeFiltered)
  unless xs.any (·.1 == "properties") do
    return .inl (.refused (.unsupported "scope, filters or pending duties"))
  if r.schemaVersion != 3 then
    return .inl (.refused (.unsupported "scope, filters or pending duties"))
  if r.limits.budget > proposalCap then
    return .inl (.refused (.exhausted "proposal budget too large"))
  match Family.deriveRoute g r.model with
  | .error why => return .inl (.refused (Family.routeReason why))
  | .ok d =>
    record ("produce v3 " ++ d.target.kind.name)
    match family r g with
    | .error why => return .inl (.refused why)
    | .ok bytes =>
      record "check v3"
      match checkFamilyBytes r g bytes with
      | .error why => return .inl (.refused why)
      | .ok o => return .inr o

namespace F0.V11.Compiled

/-- Every accepted byte sequence carries its own StepBinding. No shared
proposal, scope or witness is needed to exclude opposite answers. -/
theorem checkStepBytes_exclusive {r g a b} (x : StepJoin.Checked r g a)
    (y : StepJoin.Checked r g b) :
    x.reply.outcome = .safe ↔ y.reply.outcome = .safe := by
  have hx := x.bound.claim
  have hy := y.bound.claim
  constructor
  · intro yes
    rw [yes] at hx
    exact StepStatementV11.claim_exclusive hx hy
  · intro yes
    rw [yes] at hy
    exact StepStatementV11.claim_exclusive hy hx

-- Accept only the reserved step listing or that listing with a single
-- omitted expectation. The checker still excludes projected safety.
def stepRoute (g : Surface.Graph) (m : String) : Bool := Id.run do
  let .ok (plan, []) := prepare g m | return false
  if !plan.pending.isEmpty then return false
  let .ok (some l) := listing plan m | return false
  if l.names.isEmpty then return false
  match StepStatementV11.uncovered plan with
  | [] =>
    let .error (.reserved _) := Routing.route g m | return false
    return true
  | [("expect", _)] => return true
  | _ => return false

end F0.V11.Compiled

private def compositionFailure : ComposeMap.Reason → String
  | .fault => "fault"
  | .gap => "gap"
  | .limit => "limit"
  | .flatten => "flatten"
  | .locations => "locations"
  | .normalization => "normalization"
  | .bindings => "bindings"
  | .program => "program"
  | .coverage => "coverage"
  | .places => "places"
  | .commitment => "commitment"
  | .unsupported => "unsupported"
  | .noStart => "noStart"
  | .closure => "closure"
  | .earlier => "earlier"
  | .predicate => "predicate"
  | .description => "description"
  | .scope => "scope"
  | .settings => "settings"
  | .listing => "listing"
  | .standings => "standings"
  | .pending => "pending"
  | .outcome => "outcome"

private def reachReason : ReachStop → Reason
  | .starts => .exhausted "starts"
  | .fanout => .exhausted "fanout"
  | .states => .exhausted "states"
  | .steps => .exhausted "steps"
  | .bytes => .exhausted "proposal bytes"
  | .fuel => .exhausted "fuel"
  | .depth => .exhausted "depth"
  | .noStart => .unsupported "no start"
  | .filters => .unsupported "filters"
  | .refinements => .unsupported "refinements"
  | .expansion => .unsupported "expansion"
  | .gap => .unsupported "gap"
  | .fault => .unsupported "fault"
  | .deadlock => .unsupported "deadlock"
  | .stepFault _ => .unsupported "step fault"
  | .mapFault _ => .unsupported "map fault"
  | .specInitFault _ => .unsupported "spec init fault"
  | .specNextFault _ => .unsupported "spec next fault"
  | .inconsistent => .invalid "inconsistent reachability"

private def stepReason : StepJoin.Error → Reason
  | .bytes => .exhausted "bytes"
  | .states => .exhausted "states"
  | .steps => .exhausted "steps"
  | .timeout => .exhausted "timeout"
  | .depth => .exhausted "depth"
  | .search (.reach .steps) =>
    -- Preserve the diagnostic of the standalone step protocol.
    .exhausted "F0.V11.Compiled.StepJoin.Error.search (F0.V11.Compiled.FeedStop.reach (F0.V11.Compiled.ReachStop.steps))"
  | .search (.reach why) => reachReason why
  | .program | .search .program => .unsupported "step program"
  | .rules | .search .noRules => .unsupported "step rules"
  | .scope | .search .projection => .unsupported "step scope"
  | .version => .invalid "step version"
  | .graph => .invalid "step graph"
  | .request => .invalid "step request"
  | .format => .invalid "step format"
  | .trailing => .invalid "step trailing bytes"
  -- stepRoute permits only a lone omitted expect. Replay can establish
  -- a failure in that scope, but stepScope excludes a projected safe cover.
  | .bind (.replay .projection) => .unsupported "projected step safety"
  | .bind _ => .invalid "step binding"

private def dispatchStep (j : Json) (r : RequestBytes) (g : Surface.Graph)
    (record : String → IO Unit) : IO UInt32 := do
  unless stepRoute g r.model do return ← emit j (.refused (.unsupported "step scope"))
  if r.limits.budget > proposalCap then
    return ← emit j (.refused (.exhausted "proposal budget too large"))
  record "produce v4"
  match StepJoin.produce r g with
  | .error e => emit j (.refused (stepReason e))
  | .ok bytes =>
    record "check v4"
    match checkStepBytes r g bytes with
    | .error e => emit j (.refused (stepReason e))
    | .ok checked =>
      record "done"
      match StepJoin.render checked with
      | .error e => emit j (.refused (stepReason e))
      | .ok (status, body) =>
        if body.size > replyCap then return ← emit j (.refused (.exhausted "reply too large"))
        let stdout ← IO.getStdout
        stdout.write (header body.size)
        stdout.write body
        stdout.flush
        return status

-- TYPEJOIN's standalone controls also contain a main. Keep their producer
-- and rendering outside the theorem imports and out of the control harness.
namespace F0.V11.Compiled.TypeJoin

-- Producer only. Charge the v3 codec's byte and allocation allowances
-- before each append, including the variable-sized source maps.
namespace Write
structure Buffer where
  bytes : ByteArray
  limits : Limits
  left : Nat

abbrev Put := StateT Buffer (Except Reason)

private def emit (b : UInt8) : Put Unit := do
  let out ← get
  if out.bytes.size ≥ cap out.limits then throw (.exhausted "proposal bytes")
  if out.left == 0 then throw (.exhausted "allocation")
  set { out with bytes := out.bytes.push b, left := out.left - 1 }

private def number : Nat → Nat → Put Unit
  | 0, _ => throw (.exhausted "integer width")
  | fuel + 1, n => do
    if n < 128 then emit n.toUInt8
    else
      emit (128 + n % 128).toUInt8
      number fuel (n / 128)

private def nat := number Temporal.maxDigits

private def entries {α : Type} (limit : Nat) (one : α → Put Unit) (xs : List α) : Put Unit := do
  let n := xs.length
  if n > limit then throw (.exhausted "entries")
  nat n
  let out ← get
  if 2 * n > out.left then throw (.exhausted "allocation")
  set { out with left := out.left - 2 * n }
  for x in xs do one x

private def vector {α : Type} (one : α → Put Unit) (xs : List α) : Put Unit :=
  entries Temporal.maxLength one xs

private def text (s : String) : Put Unit := do
  if s.utf8ByteSize > Temporal.maxLength then throw (.exhausted "name length")
  nat s.utf8ByteSize
  let out ← get
  if s.utf8ByteSize > cap out.limits - out.bytes.size then throw (.exhausted "proposal bytes")
  if s.utf8ByteSize > out.left then throw (.exhausted "allocation")
  set { out with bytes := out.bytes ++ s.toUTF8, left := out.left - s.utf8ByteSize }

private def value : Nat → V → Put Unit
  | 0, _ => throw (.exhausted "value depth")
  | depth + 1, v => do
    match v with
    | .bool b => emit (if b then 1 else 0)
    | .int (.ofNat n) => emit 2; nat n
    | .int (.negSucc n) => emit 3; nat n
    | .con k vs => emit 4; nat k; vector (value depth) vs
    | .list vs => emit 5; vector (value depth) vs

private def state := value Temporal.maxDepth

private def tree : Nat → Tree → Put Unit
  | 0, _ => throw (.exhausted "tree depth")
  | _ + 1, .leaf => emit 0
  | d + 1, .node l v r => do emit 1; tree d l; state v; tree d r


private def place (p : Import.Place) : Put Unit := do
  text p.file
  nat p.index

private def origin : Import.Origin → Put Unit
  | .entry f m k => do emit 0; text f; text m; nat k
  | .value p => do emit 1; place p
  | .given p k => do emit 2; place p; nat k

private def frame (r : RequestBytes) (e : ComposeMap.Evidence) : Put Unit := do
  emit 5
  text r.model
  text r.requestId
  vector (fun b => do text b.effect; text b.handler; nat b.position) e.bindings
  match e.locations with
  | none => emit 0
  | some l =>
    emit 1
    vector place l.items
    vector origin l.origins
    vector (fun c => do text c.effect; text c.handler; text c.name) l.copies
  match e.proof with
  | .tree t => emit 0; tree Temporal.maxDepth t
  | .state tr i =>
    emit 1
    entries (min (states r.limits) (r.limits.maxSteps + 1)) state tr
    nat i

def encode (r : RequestBytes) (e : ComposeMap.Evidence) : Except Reason ByteArray := do
  let (_, out) ← (frame r e).run ⟨ByteArray.empty, r.limits, 3 * cap r.limits⟩
  return out.bytes
end Write

def produce (r : RequestBytes) (g : Surface.Graph) : Except Reason ByteArray := do
  unless r.schemaVersion == 5 && matchesGraph r g && selected g do throw (.unsupported "route")
  let n := states r.limits
  let lim : ComposeFeed.Limits := ⟨1000000000, ⟨n, 10000, n, r.limits.maxSteps, cap r.limits, 10000000⟩⟩
  let e ← (ComposeFeed.propose g r.model lim).mapError fun
    | .reach why => reachReason why
    | .graph => .unsupported "composition graph"
    | .fair => .unsupported "composition fairness"
    | .unsupportedEdge => .unsupported "composition edge"
    | .check .limit => .exhausted "composition limit"
    | .check why => .unsupported (compositionFailure why)
  Write.encode r e

open Lean (Json toJson)

private def originJson : Import.Origin → Json
  | .entry f m k => .arr #[.str "entry", .str f, .str m, toJson k]
  | .value p => .arr #[.str "value", .str p.file, toJson p.index]
  | .given p k => .arr #[.str "given", .str p.file, toJson p.index, toJson k]

private def places (l : ComposeMap.Locations) : Json :=
  .arr #[.arr (l.items.map fun p => Json.arr #[.str p.file, toJson p.index]).toArray,
    .arr (l.origins.map originJson).toArray,
    .arr (l.copies.map fun c => Json.arr #[.str c.effect, .str c.handler, .str c.name]).toArray]

private def renderValue : Nat → V → Except String Json
  | 0, _ => .error "value depth"
  | _ + 1, .bool b => .ok (.bool b)
  | _ + 1, .int n => .ok (toJson n)
  | d + 1, .con k vs => do
    return Json.mkObj [("k", toJson k), ("a", .arr (← vs.mapM (renderValue d)).toArray)]
  | d + 1, .list vs => do return .arr (← vs.mapM (renderValue d)).toArray

-- Only a sealed reply reaches the wire. The checked statement, ordered
-- source maps and physical predicate slot survive transport. Rust expects
-- forward observations, whereas ComposeCheck replays a reversed list.
def render (o : TypeJoin.Reply) : Except String (Json × UInt32) := do
  let x := report o.decision
  unless full x do throw "scope"
  let (statement, whereFrom) := match o.decision with
    | .direct _ => ("ComposeStatementV11.Claim", Json.arr #[])
    | .imported l _ => ("ComposeStatementV11.ImportClaim", places l)
  let bs := x.bindings.map fun b => Json.arr #[.str b.effect, .str b.handler, toJson b.position]
  let header := Json.arr #[toJson o.schemaVersion, .str o.requestId, .str o.model, .str "full",
    toJson x.idle, .arr #[.str statement, .arr bs.toArray, whereFrom]]
  match x.out, o.evidence.proof with
  | .safe, .tree t =>
    return (.arr #[header, .arr #[.str "safe", toJson t.count]], 0)
  | .violation tr (.predicateFalse i), .state _ _ =>
    let forward ← tr.reverse.mapM (renderValue Temporal.maxDepth)
    return (.arr #[header, .arr #[.str "predicateFalse", toJson i, .arr forward.toArray]], 1)
  | _, _ => throw "unknown outcome"

end F0.V11.Compiled.TypeJoin

private def dispatchType (j : Json) (r : RequestBytes) (g : Surface.Graph)
    (record : String → IO Unit) : IO UInt32 := do
  if r.limits.budget > proposalCap then
    return ← emit j (.refused (.exhausted "proposal budget too large"))
  record "produce v5"
  match TypeJoin.produce r g with
  | .error why => emit j (.refused why)
  | .ok bytes =>
    record "check v5"
    match TypeJoin.checkTypeBytes r g bytes with
    | .error why => emit j (.refused why)
    | .ok checked =>
      record "done"
      match TypeJoin.render checked with
      | .error why => emit j (.refused (.unsupported why))
      | .ok (payload, code) =>
        let body := payload.compress.toUTF8
        if body.size > replyCap then return ← emit j (.refused (.exhausted "reply too large"))
        let stdout ← IO.getStdout
        stdout.write (header body.size)
        stdout.write body
        stdout.flush
        return code

private def bindingJson (b : RefinementBinding) : Json :=
  Json.mkObj [("slot", occurrenceJson b.slot), ("specPath", Lean.toJson b.specPath),
    ("mapPath", Lean.toJson b.mapPath), ("specFile", .str b.specFile), ("mapFile", .str b.mapFile),
    ("initFile", .str b.initFile), ("nextFile", .str b.nextFile)]

private def renderJoint (r : RequestBytes) (o : Joint.CheckedResponse) : Json × UInt32 :=
  let h := o.decision
  let steps := match h.steps with
    | none => #[]
    | some s => (s.names.zipIdx.map fun (name, i) =>
      Json.arr #[Lean.toJson s.position, Lean.toJson i, .str name]).toArray
  let metadata := fun (scope finding : String) => Json.mkObj [
    ("schema_version", Lean.toJson r.schemaVersion), ("request_id", .str r.requestId),
    ("model", .str r.model), ("statement", .str h.statement), ("scope", .str scope),
    ("finding", .str finding), ("search_reported_states", Lean.toJson h.reported),
    ("keys", .arr (h.keys.map occurrenceJson).toArray), ("properties", Lean.toJson o.properties),
    ("steps", .arr steps), ("source", .arr (h.source.map instanceJson).toArray),
    ("views", .arr (h.views.map occurrenceJson).toArray),
    ("target", .arr (h.target.map instanceJson).toArray), ("maps", .arr (h.maps.map bindingJson).toArray),
    ("assumptions", Lean.toJson o.assumptions), ("invariants", Lean.toJson o.invariants),
    ("deadlock", .bool h.deadlock), ("terminal", .bool h.terminal)]
  match h.finding with
  | .holds => (metadata "full" "holds", 0)
  | .refuted e omitted =>
    let scope := if omitted.isEmpty then "full" else "projected"
    let other := (List.range e.target.length).filter (· != e.clause)
    (Json.mkObj [("refuted", metadata scope "fairness_false"),
      ("failure", Json.mkObj [
        ("slot", occurrenceJson e.binding.slot), ("clause", Lean.toJson e.clause),
        ("instance", instanceJson e.broken), ("path", .arr (statesJson e.path.states).toArray),
        ("back", Lean.toJson e.path.stem.length), ("base_safety", .str "unproved_by_refutation"),
        ("omitted", Lean.toJson omitted), ("undecided_target", Lean.toJson other),
        ("undecided_properties", .arr (h.keys.map occurrenceJson).toArray)])], 1)

private def dispatchJoint (j : Json) (r : RequestBytes) (g : Surface.Graph) : IO UInt32 := do
  match Joint.runChecked r g with
  | .error why => JointViolation.dispatch r g why stateJson header replyCap (fun e => emit j (.refused e))
  | .ok checked =>
    let (payload, code) := renderJoint r checked
    let body := payload.compress.toUTF8
    if body.size > replyCap then return ← emit j (.refused (.exhausted "reply too large"))
    let stdout ← IO.getStdout
    stdout.write (header body.size)
    stdout.write body
    stdout.flush
    return code

def main (args : List String) : IO UInt32 := do
  let stream ← IO.getStdin
  let h ← readExact stream 4
  if h.size != 4 then return ← emit .null (.refused (.invalid "truncated header"))
  let n := h.data.foldl (fun size b => size * 256 + b.toNat) 0
  if n > requestCap then return ← emit .null (.refused (.exhausted "request too large"))
  let body ← readExact stream n
  if body.size != n then return ← emit .null (.refused (.invalid "truncated request"))
  let some text := String.fromUTF8? body | return ← emit .null (.refused (.invalid "invalid UTF-8"))
  let .ok (j, lo, hi) := Std.Internal.Parsec.String.Parser.run envelope text
    | return ← emit .null (.refused (.invalid "invalid JSON"))
  unless integerSyntax text do return ← emit j (.refused (.invalid "expected integers"))
  unless (← stream.read 1).isEmpty do return ← emit j (.refused (.invalid "trailing request data"))
  -- The JSON parser consumes whitespace after a value. Exclude it from graphBytes.
  let mut stop := hi
  while stop > lo && ([9, 10, 13, 32] : List UInt8).contains (body[stop - 1]?.getD 0) do
    stop := stop - 1
  match validate j (body.extract lo stop) with
  | .error reason => emit j (.refused (.invalid reason))
  | .ok (r, g) =>
    if r.schemaVersion == 11 then
      return ← NativeOdds.dispatch r g stateJson header replyCap refusalJson
    -- Refuse randomness anywhere in the remaining v3–10 graphs,
    -- including unused helpers. Keep legacy v1/v2 behavior unchanged.
    if r.schemaVersion ≥ 3 && hasDraw (Lean.Json.Parser.maxDepth + 1) (Surface.encGraph g) then
      return ← emit j (.refused (.unsupported "random choice"))
    -- The measurement recipe opts in. Ordinary invocations keep stderr empty.
    let record := fun (stage : String) => do
      if args == ["--measure"] then IO.eprintln s!"{stage} {← IO.monoNanosNow}"
    if r.schemaVersion == 4 then return ← dispatchStep j r g record
    if r.schemaVersion == 5 then return ← dispatchType j r g record
    if r.schemaVersion == 7 then return ← NativeRefine.dispatch r g header (fun why => emit j (.refused why))
    if r.schemaVersion == 10 then
      return ← NativeFiltered.dispatch r g replyCap header dutyJson instanceJson stateJson (fun why => emit j (.refused why))
    if [6, 8, 9].contains r.schemaVersion then return ← dispatchJoint j r g
    if (r.schemaVersion == 1 || r.schemaVersion == 3) && Expect.selected g r.model then
      return ← Expect.dispatch r g header replyCap dutyJson stateJson failureJson familyMetadata
        (fun why => emit j (.refused why))
    let answer ← dispatchNative r g record proposeFamily
    record "done"
    match answer with
    | .inl legacy => emit j legacy
    | .inr checked => emitFamily j checked
