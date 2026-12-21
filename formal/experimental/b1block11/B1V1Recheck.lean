import B1V1Matrix

/- First read. The fixture parent contributes the expected identity.
   Kernel reduction recomputes the layout, issuer check, production and
   full components on the packet without importing a preflight answer. -/
namespace B1.V1.Scheduled.Sample
open F0029.RustSearch

set_option maxRecDepth 32768
set_option maxHeartbeats 32000000
set_option Elab.async false

def rotor := matrixRead% "orbit"
def meterInput := matrixRead% "front"
def jugInput := matrixRead% "die_hard"

theorem reclassified :
    rotor.confirmed rotor.packet.id = true ∧
    meterInput.confirmed meterInput.packet.id = true ∧
    jugInput.confirmed jugInput.packet.id = true :=
  ⟨by decide +kernel,by decide +kernel,by decide +kernel⟩

theorem reports :
    rotor.result = .closure 3 ∧
    meterInput.result = .invariant ⟨"Meter::limit",1,1,3⟩ ∧
    jugInput.result = .invariant ⟨"State::not_solved",0,1,7⟩ :=
  ⟨by decide +kernel,by decide +kernel,by decide +kernel⟩

private def changed (f : Packet → Packet) : Bool :=
  ({rotor with packet := f rotor.packet} : Wrapper).confirmed rotor.packet.id

theorem stale :
    changed (fun p => {p with graph := {p.graph with entry := ""}}) = false ∧
    ({rotor with issuer := "vrai.recording/1"} : Wrapper).confirmed rotor.packet.id = false ∧
    changed (fun p => {p with requests := p.requests.reverse}) = false :=
  ⟨by decide +kernel,by decide +kernel,by decide +kernel⟩

#print axioms reclassified
#print axioms stale
end B1.V1.Scheduled.Sample
