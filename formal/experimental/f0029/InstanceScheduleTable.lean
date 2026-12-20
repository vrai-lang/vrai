import InstanceScheduleInput
import InstanceScheduleData

namespace F0029.Instance.Case
open _root_.Surface Schedule
set_option maxRecDepth 32768
set_option maxHeartbeats 16000000
set_option Elab.async false

def carriers := groups book witness.header.domains

theorem valueTable : Table pendingValues carriers constants annotations := by
  refine ⟨⟨?_,?_,?_,?_⟩,typeAt⟩
  all_goals unfold pendingValues; rw [Schedule.frame,assigned.built.frame,definitions.frame]
  · exact ⟨rfl,by kernel_rfl,by kernel_rfl,rfl,rfl,rfl,rfl⟩
  · rfl
  · change book.atoms = carriers.foldl add {}
    kernel_rfl
  · exact bindings.exact

deriving instance Lean.ToExpr for Check.Ty
deriving instance Lean.ToExpr for Input

elab "requests%" : term => return Lean.toExpr (inputs constants annotations)
def requests : List Input := requests%

theorem requestsMatch : requests ≠ [] ∧ keys = requests.map Input.key ∧
    listed constants annotations requests := by
  refine ⟨?_,by kernel_rfl,by unfold listed; kernel_rfl⟩
  have ok : requests.isEmpty = false := by kernel_rfl
  intro empty
  rw [empty] at ok
  contradiction

#print axioms valueTable
run_cmd Induction.audit ``valueTable
run_cmd Induction.audit ``requestsMatch
end F0029.Instance.Case
