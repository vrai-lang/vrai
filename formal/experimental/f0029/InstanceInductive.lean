import InstanceOrigin
import DriverResult

namespace F0029.Induction.Run
open Instance Pipeline.Surface
set_option maxRecDepth 32768
set_option maxHeartbeats 4000000
set_option Elab.async false

/-- No tree or family induction theorem enters this proof. The graph
of the projected fixed result must be the actual driver export. -/
theorem productionInduction :
    Tr.accept raw.1 raw.2 = .ok (familyFull header.labels.length) ∧
    ElabSafe (Tr.Frontend.tr raw.1) raw.2 := by
  have same : raw = (subjects.requested,raw.2) := by kernel_rfl
  have link := exportLinked
  rw [same] at link ⊢
  exact ⟨link.accepted,link.inductiveSafe certified⟩

#print axioms productionInduction
run_cmd audit ``productionInduction
end F0029.Induction.Run
