import ReceiptConsistency
import ReceiptPacket
import RustSearchKernel

namespace F0029.Bridge
open Induction.Run RustSearch Pipeline.Surface
set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 8000000

theorem matched : AtAnchor packet := by
  unfold AtAnchor
  constructor <;> kernel_rfl

theorem changes : Corruptions packet raw.1 raw.2 call.options target.source.frame.header := by
  reject_packet_changes

abbrev translated := familyFull header.labels.length

theorem productionPacket : Tr.accept packet.graph packet.id.model = .ok translated := by
  rw [matched.graph,matched.model,← originalExport.1]
  exact acceptedAnchor

theorem rows : Kernel.Components packet translated.model.M (.closure 34) := by
  have same : Kernel.capture = (packet,translated.model.M,.closure 34) := by kernel_rfl
  have h := Kernel.checked
  rw [same] at h
  exact h

def Inventory (st : _root_.Surface.Check.St) :=
  ∀ b c, _root_.Scope.Bound limits packet.graph packet.call b →
    Machine.produce packet.graph packet.id.model = some c →
    align packet st translated b c = .ok ()

theorem recorded : ∃ st, Front.run packet.graph packet.id.model = .ok st := by
  rw [matched.graph,matched.model,← originalExport.1]
  obtain ⟨st,h⟩ := components header.labels.length (of_decide_eq_true (by kernel_rfl))
  have ok := Family.Decl.front_run h.check
  rw [original] at ok
  exact ⟨st,ok⟩

theorem complete {plain st}
    (accepted : _root_.Surface.Check.checkModel packet.graph packet.id.model false = .ok plain)
    (front : Front.run packet.graph packet.id.model = .ok st)
    (inventory : Inventory st) :
    ∃ s, FiniteAt target call.options packet (.closure 34) s :=
  (joint matched (rows.establish accepted front productionPacket rfl inventory)).1

#print axioms matched
#print axioms changes
#print axioms productionPacket
#print axioms rows
#print axioms recorded
#print axioms complete
run_cmd Induction.audit ``matched
run_cmd Induction.audit ``changes
run_cmd Induction.audit ``productionPacket
run_cmd Induction.audit ``rows
run_cmd Induction.audit ``recorded
run_cmd Induction.audit ``complete
end F0029.Bridge
