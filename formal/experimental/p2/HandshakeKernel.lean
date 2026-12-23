import Crossing

/- Private provider for the unmodified RustSearchVerify gate (replace only
   InstanceRustInventory with HandshakeKernel). No recording claim is issued. -/
namespace F0029.RustSearch
namespace Handshake
open B1.V1.Receiver.Terminal.Capture

def proposal (i : Input) : Packet × Result :=
  (i.packet, .closure i.packet.distinct)

/-- Keep the entire quotation, including the raw wire and terminal call sites
    that are absent from Packet. The parent identity is part of Input too. -/
def reread (i : Input) (_ : i = second) : Packet × Result := proposal i

structure Checked (i : Input) (q : Packet) (result : Result) : Prop where
  same : i = second
  packet : q = i.packet
  answer : result = .closure q.distinct
  structural : Verified

theorem Checked.safe {i q result} (ok : Checked i q result) :
    SourceSem.Safe q.graph q.id.model := by
  rw [ok.packet, ok.same]
  exact ok.structural.source.safe

end Handshake

scoped notation "rustCapture%" => Handshake.reread p2Capture% (by kernel_rfl)
scoped notation "packetContract%" => Handshake.Checked p2Capture%

namespace Kernel
open B1.V1.Receiver.Terminal.Capture

def proposedPacket : Packet × Result := Handshake.proposal second

theorem established : Handshake.Checked second proposedPacket.1 proposedPacket.2 :=
  ⟨rfl, rfl, rfl, verified⟩

end Kernel
end F0029.RustSearch
