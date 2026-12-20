import InstanceInput
import FamilyChecked

/- Bridge an every-N derivation to a fixed certificate at the original
export. The size comes from the source. In particular, choosing a second
model of the same size or substituting another property list cannot work. -/
namespace F0029.Instance.Run
open _root_.Surface Family.Decl
set_option maxRecDepth 32768
set_option maxHeartbeats 4000000
set_option Elab.async false

open Induction.Run in
theorem completed : Completed := by
  let n := Induction.Run.header.labels.length
  obtain ⟨u,v,accepted,_⟩ := checkerAcceptance n (of_decide_eq_true (by kernel_rfl))
  have graph : graphAt n = subject.1 := original.trans (by kernel_rfl)
  have startEq : Induction.Run.initial (labels n) = initial := by
    unfold Induction.Run.initial initial
    rw [show withLabels (labels n) = subject.1 from graph,
        show rootFile (labels n) = file by kernel_rfl,
        show rootModel (labels n) = selected by kernel_rfl]
  rw [startEq,show specialized (labels n) = header by kernel_rfl,
      show Induction.Run.methods = methods by kernel_rfl] at accepted
  exact ⟨_,u,v,accepted⟩

#print axioms completed
run_cmd Induction.audit ``completed
end F0029.Instance.Run
