import Crossing
import IssuerData

namespace F0029.RustSearch
open Handshake.V1

scoped notation "rustCapture%" => Handshake.V1.Subject.proposal issuerSubject%
scoped notation "packetContract%" =>
  Handshake.V1.Certifies Handshake.V1.contract Handshake.V1.initial issuerSubject%

namespace Kernel
open B1.V1.Receiver.Terminal.Capture
set_option maxRecDepth 32768
set_option maxHeartbeats 64000000

def proposedPacket : Packet × Result := (initial.packet, .closure initial.packet.distinct)

theorem established : Certifies contract initial initial proposedPacket.1 proposedPacket.2 := by
  have same : initial = ⟨second.raw, second.expected, second.packet,
      second.calls.map fun c => (c.target, c.call, c.receiver)⟩ := by kernel_rfl
  unfold proposedPacket
  rw [same]
  obtain ⟨ctx, starts, eq, cl, all⟩ := verified.source.closed
  exact ⟨rfl, rfl, rfl, ⟨by kernel_rfl, by kernel_rfl⟩,
    ⟨verified.pinned.1, verified.pinned.2⟩, by kernel_rfl, by kernel_rfl,
    ⟨rfl, rfl, rfl⟩, by kernel_rfl, by kernel_rfl, verified.order, verified.arms,
    ⟨xs, verified.closure, by kernel_rfl⟩,
    ⟨verified.count.2, rfl⟩, verified.source.safe,
    ctx, starts, ss, eq, cl, verified.source.count.trans verified.count.2, all⟩

end Kernel
end F0029.RustSearch
