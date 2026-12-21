import ScaleInput
import RustSearchChunks

/- Time only the existing source obligation on a fresh capture. No group,
   row theorem or component from a previous attempt is imported. -/
namespace F0029.Indexed.Sample
open RustSearch
set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 64000000

elab "sourcePacket%" : term => do
  let (p, _) ← RustSearch.Scale.readClosure true
  return Lean.toExpr p

def packet : Packet := sourcePacket%
def states := (sourceRows packet.program (Kernel.rawRows packet.answer)).getD []

theorem subject : CertifiedRun.continuationFree packet.program = true ∧
    packet.answer = .closure (Kernel.rawRows packet.answer) ∧
    sourceRows packet.program (Kernel.rawRows packet.answer) = some states := by
  exact ⟨by decide +kernel, rfl, by decide +kernel⟩

-- Use precisely the driver's charge and proof tactic.
open Lean Elab Tactic in
elab "priceSource" : tactic => do
  let widths := SourceSem.Chunks.plan packet.graph packet.id.model states 112
  RustSearch.Kernel.scanAll widths

private def mark : IO Unit := do
  IO.FS.writeFile "source-start" (toString (← IO.monoNanosNow))

run_cmd do mark
theorem independent : SourceSem.checkSafe packet.graph packet.id.model states = true := by
  refine SourceSem.Chunks.finish (by decide +kernel) ?_
  priceSource
run_cmd do IO.FS.writeFile "source-end" (toString (← IO.monoNanosNow))

#print axioms subject
#print axioms independent
end F0029.Indexed.Sample
