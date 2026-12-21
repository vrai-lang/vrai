import RustSearchPacket

/- Private diagnostic only. Compiled separately against each packet library.
   There is exactly one external reader. No version sniffing or retries. -/
namespace Pillar
open Lean (Json toJson fromJson?)
open F0029.RustSearch

inductive Issuer where
  | source | recording | blocked
  deriving DecidableEq

def Issuer.tag : Issuer → String
  | .source => "vrai.b0-source/1"
  | .recording => "vrai.recording/1"
  | .blocked => "vrai.deadlock/1"

def readPacket (expected : Issuer) (raw : Json) : Except String Packet := do
  let tag ← raw.getObjValAs? String "contract"
  let body := Json.obj ((← raw.getObj?).erase "contract")
  let w : Wire ← fromJson? body
  unless tag == expected.tag && w.schema == "vrai.rust-search/3" &&
      toJson w == body do throw "unexpected /3 packet or issuer"
  -- The two libraries have incompatible Answer inductives. Reuse exactly
  -- one typed payload validator after checking the entire /3 envelope.
  let blocked := decide (expected = .blocked)
  unless (w.kind == "deadlock") == blocked do throw "wrong failure contract"
  let payload := { w with schema := if blocked then "vrai.rust-search/2" else "vrai.rust-search/1" }
  let p ← decode (toJson payload)
  unless p.program.model.deadlock == blocked do throw "deadlock policy mismatch"
  unless CertifiedRun.continuationFree p.program do throw "nested action continuation (#608)"
  return p

def readInput : IO Json := do
  IO.ofExcept (Json.parse (← IO.FS.readFile "packet.json"))

/-- A proposed result for the parent test only. No certificate or Run.verified. -/
def proposal (issuer : Issuer) (p : Packet) (result : Json) : IO Unit := do
  let input ← IO.FS.readFile "input"
  unless digest input do throw (IO.userError "bad packet digest")
  let reply := Json.mkObj [("schema", .str "vrai.rust-search-claim/3"),
    ("contract", .str issuer.tag), ("input", .str input), ("run", .str p.id.run),
    ("model", .str p.id.model), ("result", result)]
  IO.FS.writeFile "proposal.json" reply.compress

end Pillar
