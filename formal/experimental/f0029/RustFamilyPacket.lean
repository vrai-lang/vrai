import RustSearchInventory
import FamilyAcceptedFull

/- Use the family proof at the size *in this export*. No appeal to the
   all-size safety theorem establishes anything about a Rust invocation. -/
namespace F0029.RustSearch.Kernel.Anchor
open Pipeline.Surface Induction.Run
open _root_.Surface.Check (St)

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 8000000

abbrev size := header.labels.length
abbrev translated := familyFull size

theorem positive : 0 < size := of_decide_eq_true (by kernel_rfl)

-- The family quotation is independent of the packet quotation. Compare
-- complete graphs, including filenames and spans, before transporting.
theorem selected : capture.1.graph = Induction.Run.request.1 ∧
    capture.1.id.model = Induction.Run.request.2 := by
  constructor <;> kernel_rfl

theorem production : Tr.accept capture.1.graph capture.1.id.model = .ok translated := by
  rw [selected.1,selected.2]
  exact acceptedAnchor

theorem candidate : translated.model.M = capture.2.1 := by kernel_rfl

theorem recording {s : St} (c : Induction.Run.Components size s) :
    Front.run capture.1.graph capture.1.id.model = .ok s := by
  have ok := Family.Decl.front_run c.check
  rw [selected.1,selected.2,← original]
  exact ok

/-- Remaining obligations on this same packet. The plain checker has
    recording off. Alignment uses the actual recorded checker state. -/
theorem attachFamily
    (plain : ∃ s, _root_.Surface.Check.checkModel capture.1.graph capture.1.id.model false = .ok s)
    (inventory : ∀ s, Induction.Run.Components size s →
      align capture.1 s translated Kernel.admitted produced = .ok ()) :
    Established capture.1 capture.2.2 := by
  obtain ⟨u,accepted⟩ := plain
  obtain ⟨s,c⟩ := components size positive
  exact Kernel.checked.establish accepted (recording c) production candidate
    (inventoryOf (inventory s c))

#print axioms production
#print axioms candidate
#print axioms recording
#print axioms attachFamily
run_cmd Induction.audit ``production
run_cmd Induction.audit ``candidate
run_cmd Induction.audit ``recording
run_cmd Induction.audit ``attachFamily
end F0029.RustSearch.Kernel.Anchor
