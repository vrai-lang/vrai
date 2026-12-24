import RustSearchKernel
import InstanceInput

/- Negative control. Load a packet and a separately quoted instance from
   the same file with a different model selection. -/
namespace F0029.RustSearch.Kernel
open Instance.Run (subject)
set_option Elab.async false
set_option maxRecDepth 32768

theorem rejectSwap : subject.1 = capture.1.graph ∧
    subject ≠ (capture.1.graph, capture.1.id.model) := by
  have diff : subject.2 ≠ capture.1.id.model := of_decide_eq_true (by kernel_rfl)
  exact ⟨by kernel_rfl,fun same => diff (congrArg Prod.snd same)⟩

#print axioms rejectSwap
run_cmd Induction.audit ``rejectSwap
end F0029.RustSearch.Kernel
