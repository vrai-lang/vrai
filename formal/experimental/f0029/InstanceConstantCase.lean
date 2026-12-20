import InstanceConstants
import InstanceTypeCase

namespace F0029.Instance.Case
open _root_.Surface Constants
set_option maxRecDepth 32768
set_option maxHeartbeats 16000000
set_option Elab.async false

def constants := (rows witness.header.given units).get (by kernel_rfl)

theorem bindings : Bound witness file model units book constants := by
  exact Constants.bind types (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)
    (by kernel_rfl) (of_decide_eq_true (by kernel_rfl)) (by kernel_rfl)

#eval constants.map fun (k,c) => (k,c.unit,c.valueUnit,c.fromModel)
#print axioms bindings
run_cmd Induction.audit ``bindings
end F0029.Instance.Case
