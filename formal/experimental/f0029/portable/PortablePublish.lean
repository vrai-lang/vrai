import PublishInput
import PortableBase
import PortableGraph
import ProductionEndpoints

namespace F0029.Induction.Run
open Machine Pipeline.Surface

set_option Elab.async false

-- Retain the reader's two expected expressions for structural comparison
-- in a separate environment. Never elaborate report text.
def expectedExport : Prop := ElabSafe (Tr.Frontend.tr raw.1) raw.2
def expectedPublish : Prop := ∀ n : Nat, 0 < n →
    ElabSafe (Tr.Frontend.tr (graphAt n)) "workers"

example : expectedExport := checkedExport
example : expectedPublish := checkedPublish

theorem portableAnchor :
    graphAt 2 = raw.1 ∧ raw.2 = "workers" ∧ requestedFamily = "Worker" := by
  have anchor : header.labels.length = 2 := by kernel_rfl
  have same := original
  rw [anchor, inputExact] at same
  exact ⟨same, by kernel_rfl, by kernel_rfl⟩

run_cmd do
  Portable.checkGraph Portable.publish (← Lean.getEnv) ``raw
  audit ``checkedExport
  audit ``checkedPublish
  audit ``slotAgreement
  audit ``originalRequest
  audit ``portableAnchor

#print axioms checkedExport
#print axioms checkedPublish

end F0029.Induction.Run
