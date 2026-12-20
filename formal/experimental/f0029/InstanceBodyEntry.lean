import InstanceCallCase

namespace F0029.Instance.Case
open _root_.Surface
set_option maxRecDepth 32768
set_option maxHeartbeats 16000000

theorem bodyEntry : Check.checkModelInfo subject.1 subject.2 true false =
    Calls.atBodies declared :=
  assigned.bodyEntry (by kernel_rfl)

#print axioms bodyEntry
run_cmd Induction.audit ``bodyEntry
end F0029.Instance.Case
