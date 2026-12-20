import InstanceValueCase
import InstanceConstantLoop

namespace F0029.Instance.Case
open _root_.Surface Literal
set_option maxRecDepth 32768
set_option maxHeartbeats 16000000
set_option Elab.async false

def onlyLiteral := literals.head evaluated.1

theorem schedule : Check.defineConsts.run inputState =
    .ok ([],recorded (typed inputState onlyLiteral.key) onlyLiteral.pos) :=
  Literal.singleton (evaluated.2 onlyLiteral (List.head_mem evaluated.1)) rfl (by kernel_rfl)

#print axioms schedule
run_cmd Induction.audit ``schedule
end F0029.Instance.Case
