import InstanceFieldCase
import InstanceTargets

namespace F0029.Instance.Case
open _root_.Surface
open Pipeline.Surface.Tr.Fragment (headers headerKey)
set_option maxRecDepth 32768
set_option maxHeartbeats 24000000
set_option Elab.async false

def items := units[0]!.file.items
def declared := Calls.result (Calls.schema witness) (Fields.ids book) ownerId items populated

theorem assigned : Calls.Assigned witness file model units book constants
    populated ownerId stateFields declared :=
  Calls.assign definitions (by kernel_rfl) (of_decide_eq_true (by kernel_rfl))
    (by kernel_rfl) (of_decide_eq_true (by kernel_rfl)) (by kernel_rfl)
    (of_decide_eq_true (by kernel_rfl)) (by kernel_rfl)

#eval (items.flatMap headers).map headerKey
#eval (Calls.targets witness ownerId).map Prod.fst
#print axioms assigned
run_cmd Induction.audit ``assigned
end F0029.Instance.Case
