import InstanceCallCase
import InstanceValueCase
import InstanceLive

namespace F0029.Instance.Case
set_option maxRecDepth 32768
set_option maxHeartbeats 16000000
set_option Elab.async false

theorem live : literals ≠ [] ∧ ∀ v ∈ literals, Literal.Agrees witness declared v :=
  ⟨evaluated.1,fun v hv => assigned.live hv (evaluated.2 v hv)⟩

#print axioms live
run_cmd Induction.audit ``live
end F0029.Instance.Case
