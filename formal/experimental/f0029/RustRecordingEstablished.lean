import RustSearchProjection
import B0V1Route

/-! For a grammar exclusion, establish the entire recording contract
    directly using the shared projections, including handle discipline. -/
namespace F0029.RustSearch.Kernel
open Pipeline.Surface
set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 12000000

theorem selected : B0.V1.route capture.1.graph capture.1.id.model = .ok .recording ∧
    CertifiedRun.continuationFree capture.1.program = true := by
  exact ⟨by kernel_rfl,by kernel_rfl⟩

theorem recording : ∃ st t,
    Front.run capture.1.graph capture.1.id.model = .ok st ∧
    Tr.accept capture.1.graph capture.1.id.model = .ok t ∧
    t.model.M = capture.2.1 ∧ align capture.1 st t admitted produced = .ok () := by
  obtain ⟨st,t,record,tr,discipline,same,tests⟩ := recordedProjections
  have front : Front.run capture.1.graph capture.1.id.model = .ok st := by
    unfold Front.run
    rw [record]
    rfl
  exact ⟨st,t,front,Tr.accept_iff.mpr ⟨chosen.file,st,chosen.found,front,tr,discipline⟩,
    same,tests.1⟩

theorem established : Established capture.1 capture.2.2 := by
  obtain ⟨_,accepted⟩ := Plain.acceptance
  obtain ⟨_,_,front,tr,same,tests⟩ := recording
  exact checked.establish accepted front tr same (inventoryOf tests)

#print axioms selected
#print axioms recording
#print axioms established
run_cmd Induction.audit ``established
end F0029.RustSearch.Kernel
