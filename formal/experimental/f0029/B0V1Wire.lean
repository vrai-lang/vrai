import RustSearchTransport
import B0V1Route

/- Installed as RustSearchPacket only in the experimental /3 profile.
   Recompute the issuer on every read, including quotation at the gate. -/
namespace F0029.RustSearch
open Lean (Json fromJson? toJson)

def decode (raw : Json) : Except String Packet := do
  let tag ← raw.getObjValAs? String "contract"
  let body := Json.obj ((← raw.getObj?).erase "contract")
  let wire : Wire ← fromJson? body
  unless wire.schema == "vrai.rust-search/3" && toJson wire == body do
    throw "invalid versioned packet"
  let blocked := wire.kind == "deadlock"
  let schema := if blocked then "vrai.rust-search/2" else "vrai.rust-search/1"
  let p ← decodePayload (toJson {wire with schema})
  unless CertifiedRun.continuationFree p.program do
    throw "unsupported: nested action continuation (#608)"
  let expected ← match ← B0.V1.route p.graph p.id.model with
    | .source => do
      if p.program.model.deadlock then throw "enabled B0 packet"
      pure "vrai.b0-source/1"
    | .recording => pure (if blocked then "vrai.deadlock/1" else B0.V1.recording)
  unless tag == expected do throw "wrong issuing contract"
  return p

end F0029.RustSearch
