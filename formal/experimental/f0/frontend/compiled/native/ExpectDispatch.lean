import ExpectCheck
import Surface.Json
import ProposeFiltered
import ProposeFamily

/-! Untrusted producers and experimental wire support. The only authority
    to publish either outcome is the checked reading of the original graph. -/
namespace F0.V11.Compiled.Expect
open Lean (Json toJson)

private def propose (r : RequestBytes) (g : Surface.Graph) : Except Reason ByteArray := do
  if r.limits.budget > 67108864 then throw (.exhausted "proposal budget too large")
  let d ← derive g r.model
  if d.version != r.schemaVersion then throw (.unsupported "wrong version")
  match d with
  | .plain .. =>
    let .ok c := readC g r.model | throw (.unsupported "state reader")
    unless c.constraints.isEmpty do throw (.unsupported "filters")
    let q ← FilteredSearch.sift c r.limits.maxStates none [] ⟨∅, []⟩ c.base.starts
    if q.next.isEmpty then throw (.unsupported "no starts")
    let e ← FilteredSearch.bfs c r.limits r.limits.maxStates 0 q
    let size ← FilteredSearch.evidenceBytes e
    if size > Family.cap r.limits then throw (.exhausted "proposal bytes")
    let bytes ← encodeEvidence e
    if bytes.size != size then throw (.invalid "encoding size")
    return bytes
  | .time _ c _ k _ labels =>
    let tree ← Family.cover r.limits.maxStates c.base
    let e ← Family.produce r.limits (.temporal c) tree
    Family.Write.encode r (familyPlan c k labels) e

abbrev Metadata := List Family.Label → List Duty → Occurrence → Family.Description →
    Option (List (String × Json))

private def render {r g} (o : Checked r g) (duty : Duty → Json) (state : V → Json)
    (failure : SourceSem.Failure → String × Json) (metadata : Metadata) :
    Except Reason (ByteArray × UInt32) := do
  let common := fun (i : Nat) (stmt : String) =>
    [("schema_version", toJson o.reading.version), ("request_id", Json.str r.requestId),
     ("model", Json.str r.model), ("statement", Json.str stmt), ("scope", Json.str "projected"),
     ("expect", toJson i)]
  let (fields, index) ← match o.reading with
    | .plain i p _ =>
      pure (common i "SourceStatementV11.Claim" ++ [("duties", Json.arr ((dutiesOf p).map duty).toArray)], 0)
    | .time i c _ k ps ls => do
      let some rest := metadata ls (dutiesOf c.base) k (.temporal ps)
        | throw (.invalid "temporal metadata")
      pure (common i "TemporalStatementV11.Claim" ++ rest, k.index)
  let finding := match o.result.val with
    | .state (.safe n) => Json.mkObj [("safe", toJson n)]
    | .state (.violation _ why tr) =>
      let (key, slot) := failure why
      Json.mkObj [("violation", Json.mkObj [("failure", .str key), ("slot", slot),
        ("trace", .arr (tr.map state).toArray)])]
    | .holds => Json.str "holds"
    | .refuted l => Json.mkObj [("loop", Json.mkObj [("slot", toJson index),
        ("path", .arr (l.states.map state).toArray), ("back", toJson l.stem.length)])]
  let body := (Json.mkObj (fields ++ [("finding", finding)])).compress.toUTF8
  return (body, if o.result.val.positive then 0 else 1)

def dispatch (r : RequestBytes) (g : Surface.Graph) (header : Nat → ByteArray) (cap : Nat)
    (duty : Duty → Json) (state : V → Json) (failure : SourceSem.Failure → String × Json)
    (metadata : Metadata) (refuse : Reason → IO UInt32) : IO UInt32 := do
  match (propose r g >>= check r g >>= fun out => render out duty state failure metadata) with
  | .error why => refuse why
  | .ok (body, code) =>
    if body.size > cap then return ← refuse (.exhausted "reply too large")
    let stdout ← IO.getStdout
    stdout.write (header body.size)
    stdout.write body
    stdout.flush
    return code

end F0.V11.Compiled.Expect
