import InstanceAgreement
import DriverResult

namespace F0029.Instance.Run
set_option maxRecDepth 32768
set_option maxHeartbeats 4000000

-- No auxiliary invariant projection at this boundary.
theorem fixed : Agrees ∧ Induction.Result checked :=
  ⟨agreement,Induction.Run.certified⟩

#print axioms fixed
run_cmd Induction.audit ``fixed
end F0029.Instance.Run
