import ReceiptPacket
import ReceiptBoundary
import RustSearchVerify

/- Apply the same admission proof to each previously verified #585 packet.
   Neither packet can stand in for an unrelated three-manager export. -/
namespace F0029.Bridge.Existing
open RustSearch Instance.Run
set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 12000000

def opts := invocation subject.2
def selection := (_root_.Scope.admitted limits subject.1 ⟨subject.2,opts⟩).get
  (by decide +kernel)

theorem samePacket : packet = Run.capture.1 := by kernel_rfl

theorem application :
    ∃ s, FiniteAt checked opts packet Run.capture.2 s := by
  rw [samePacket]
  have a : Selected checked opts selection := by
    constructor
    · unfold _root_.Scope.Bound
      kernel_rfl
    all_goals first | kernel_rfl | exact ⟨by kernel_rfl,by kernel_rfl⟩
  have m : Matches Run.capture.1 subject.1 subject.2 opts checked.source.frame.header := by
    constructor <;> kernel_rfl
  obtain ⟨s,proof⟩ := Run.verified.receipt
  exact ⟨s,attachReceipt a m proof⟩

theorem foreign : ¬ AtAnchor Run.capture.1 := by
  intro h
  exact (of_decide_eq_true (by kernel_rfl) :
    Run.capture.1.id.model ≠ Induction.Run.raw.2) h.model

theorem rejected : Corruptions Run.capture.1 subject.1 subject.2 opts checked.source.frame.header := by
  reject_packet_changes

theorem anchorReading :
    ∃ t, Pipeline.Surface.Tr.accept subject.1 subject.2 = .ok t ∧
      (Family.OutcomesAgree t.meaning.model checked.source ↔
       Computations t.meaning.model checked.source) := by
  obtain ⟨s,h⟩ := application
  obtain ⟨_,t,_,_,_,ok,_,env⟩ := h.translated
  exact ⟨t,ok,env.remaining⟩

#print axioms anchorReading
run_cmd Induction.audit ``anchorReading
#print axioms rejected
run_cmd Induction.audit ``rejected
#print axioms application
#print axioms foreign
run_cmd Induction.audit ``application
run_cmd Induction.audit ``foreign
end F0029.Bridge.Existing
