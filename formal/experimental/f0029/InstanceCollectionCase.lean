import InstanceScheduleReads
import InstanceCollectionSets
import InstanceCollectionMaps
import InstanceCollectionValues

namespace F0029.Instance.Case
open _root_.Surface
set_option maxRecDepth 32768
set_option maxHeartbeats 18000000
set_option Elab.async false

theorem plainView : Collection.View finalState proof.after := by
  refine ⟨?_,reads⟩
  change pendingValues.atomBases = []
  unfold pendingValues
  rw [Schedule.frame,assigned.built.frame,definitions.frame]
  rfl

def translated : Collection.Batch finalState 16 requests := by
  unfold requests
  repeat' first
    | exact Collection.empty
    | refine Collection.append plainView (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) ?_ ?_
    | exact Collection.number plainView (by kernel_rfl)
    | exact Collection.label plainView (by kernel_rfl) (by kernel_rfl)
    | refine Collection.set plainView (by kernel_rfl) (by kernel_rfl) ?_
    | refine Collection.map plainView (by kernel_rfl) ?_
    | exact Collection.nil
    | refine Collection.cons ?_ ?_
    | exact Collection.endMap
    | refine Collection.entry ?_ ?_ ?_ ?_
    | (intro Φ Γ; kernel_rfl)

theorem values : requests ≠ [] ∧ ∀ i ∈ requests, Collection.Agrees witness finalState 16 i :=
  ⟨requestsMatch.1,translated.agrees (by kernel_rfl) (by kernel_rfl)⟩

#eval translated.rows.map fun r => (r.input.key, Collection.eval r.expr)
#print axioms values
run_cmd Induction.audit ``values
end F0029.Instance.Case
