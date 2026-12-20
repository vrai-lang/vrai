import InstanceOrigin
import FiniteVerify

namespace F0029.Finite.Run
open Instance Induction.Run Pipeline Pipeline.Surface
set_option maxRecDepth 32768
set_option maxHeartbeats 64000000
set_option Elab.async false

theorem sameExport : raw = (graph,selection) := by kernel_rfl

/-- Recheck the actual finite certificate against the production model.
Removing one state must invalidate both checks. -/
theorem productionClosure :
    let out := familyFull header.labels.length
    let smaller := Tree.ofList tree.toList.tail
    Tr.accept graph selection = .ok out ∧
    checkTree out.meaning.model tree = true ∧
    ElabSafe (Tr.Frontend.tr graph) selection ∧
    checkTree checked.model smaller = false ∧
    checkTree out.meaning.model smaller = false := by
  have link := exportLinked
  rw [sameExport] at link
  have cert := verified.2
  rw [show claim = .closure tree by kernel_rfl] at cert
  obtain ⟨treeOK,safe⟩ := link.closure cert
  have reject : checkTree checked.model (Tree.ofList tree.toList.tail) = false := by decide +kernel
  exact ⟨link.accepted,treeOK,safe,reject,(sameTree (link.agreement checked) _).trans reject⟩

#print axioms productionClosure
run_cmd Induction.audit ``productionClosure
end F0029.Finite.Run
