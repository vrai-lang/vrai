import InstanceRangeOutput
import DriverResult

namespace F0029.Induction.Run
set_option maxRecDepth 32768
set_option maxHeartbeats 4000000
set_option Elab.async false

/-- Require the original graph with no change to the assertions. This
pairs two checked experimental certificates, without using induction
to establish safety of the production output. -/
theorem sameFixed : raw = Instance.Case.subject ∧ target = Finite.Run.checked ∧
    subjects.auxiliary = [] ∧ Result target :=
  ⟨by kernel_rfl,by kernel_rfl,by kernel_rfl,certified⟩

#print axioms sameFixed
run_cmd audit ``sameFixed
end F0029.Induction.Run
