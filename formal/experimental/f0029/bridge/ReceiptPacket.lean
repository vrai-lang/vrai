import RustSearchQuote
import ReceiptControls

/- Read B3's original packet even if #585 refuses its rows or production
   translation. The executable inspection below cannot issue a verdict. -/
namespace F0029.Bridge
open RustSearch
set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 64000000

elab "bridgePacket%" : term => do
  let raw ← IO.FS.readFile "rust-run.json"
  let p ← IO.ofExcept (Lean.Json.parse raw >>= decode)
  return Lean.toExpr p

def packet : Packet := bridgePacket%

theorem observed : Observed packet := by decide +kernel

#eval (packet.graph.entry, packet.id.model, packet.options, packet.distinct,
  packet.requests.map fun r => (r.name,r.occurrence,r.position))
#eval inspect packet

#print axioms observed
run_cmd Induction.audit ``observed
end F0029.Bridge
