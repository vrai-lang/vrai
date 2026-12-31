import CheckBytes
import Propose
import ProposeFiltered
import ProposeFamily
import Route
import Surface.Json
import Std.Data.TreeMap

/-! Experimental v1/v2/v3 wire reader. Rust owns the immutable snapshot, digest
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
  unless version == 1 || version == 2 || version == 3 do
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
  unless Surface.encGraph g == raw && g.lowered.isEmpty do throw "unexpected graph data"
  let entry ← j.getObjValAs? String "entry"
  let model ← j.getObjValAs? String "model"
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

private partial def stateJson : F0.V11.V → Json
  | .bool b => .bool b
  | .int i => Lean.toJson i
  | .list xs => .arr (xs.map stateJson).toArray
  | .con k xs => Json.mkObj [("k", Lean.toJson k), ("a", .arr (xs.map stateJson).toArray)]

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
        | some 3 => 3
        | some 2 => 2
        | _ => 1
      (v, echo "request_id", echo "model", refusalJson why)
  (Json.mkObj [("schema_version", Lean.toJson version), ("request_id", .str rid),
    ("model", .str model), ("statement", .str "SourceStatementV11.Claim"),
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

private def emitFamily (j : Json) (o : FamilyReply) : IO UInt32 := do
  let some (bytes, code) := renderFamily o
    | return ← emit j (.refused (.unsupported "family description"))
  if bytes.size > replyCap then return ← emit j (.refused (.exhausted "reply too large"))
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
    if r.schemaVersion == 3 && hasDraw (Lean.Json.Parser.maxDepth + 1) (Surface.encGraph g) then
      return ← emit j (.refused (.unsupported "random choice"))
    -- The measurement recipe opts in. Ordinary invocations keep stderr empty.
    let record := fun (stage : String) => do
      if args == ["--measure"] then IO.eprintln s!"{stage} {← IO.monoNanosNow}"
    let answer ← dispatchNative r g record proposeFamily
    record "done"
    match answer with
    | .inl legacy => emit j legacy
    | .inr checked => emitFamily j checked
