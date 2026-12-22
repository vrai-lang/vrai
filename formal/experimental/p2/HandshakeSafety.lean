import RustSearchVerify

namespace F0029.RustSearch.Run
open B1.V1.Receiver.Terminal.Capture

set_option maxRecDepth 32768
set_option maxHeartbeats 64000000

/-- The checked four-row result and source guarantee refer to the same
    executed packet, including the identity supplied by the parent. -/
theorem handshake_safe :
    capture.1 = first.packet ∧ capture.1.id = first.expected ∧
    capture.2 = .closure 4 ∧ SourceSem.Safe capture.1.graph capture.1.id.model := by
  have ok := verified
  exact ⟨ok.packet.trans (congrArg Input.packet (ok.same.trans ok.structural.same)),
    by kernel_rfl, ok.answer.trans (congrArg Result.closure (by
      rw [ok.packet, ok.same]
      exact ok.structural.count.2)), ok.safe⟩

/-- Even a swap that leaves the decoded Packet unchanged cannot reuse the proof. -/
theorem crossed_refused (i : Input) (q : Packet) (result : Result)
    (crossed : i.raw ≠ first.raw ∨ q ≠ first.packet) :
    ¬ Handshake.Checked i q result := by
  intro ok
  have same := ok.same.trans ok.structural.same
  exact crossed.elim (· (congrArg Input.raw same))
    (· (ok.packet.trans (congrArg Input.packet same)))

end F0029.RustSearch.Run
