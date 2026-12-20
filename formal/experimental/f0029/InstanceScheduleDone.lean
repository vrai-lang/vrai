import InstanceScheduleTable
import InstanceScheduleLists

namespace F0029.Instance.Case
open _root_.Surface Schedule
open Family.Decl (slot)
open Pipeline.Surface.Tr (Cx)
set_option maxRecDepth 32768
set_option maxHeartbeats 20000000
set_option Elab.async false

def proof : Schedule.Checked pendingValues carriers constants annotations [] requests := by
  unfold requests
  repeat' first
    | exact Schedule.nil
    | refine Schedule.cons valueTable ?_ ?_
    | exact Schedule.number valueTable.toReady (by kernel_rfl)
    | exact Schedule.label valueTable.toReady (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)
    | refine Schedule.setValue valueTable.toReady ?_ (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)
    | refine Schedule.mapValue valueTable.toReady ?_ (by kernel_rfl)
    | exact Schedule.empty
    | refine Schedule.entry ?_ ?_ ?_
    | refine Schedule.element ?_ ?_

def finalState := output pendingValues proof.after

theorem constantPass : Check.defineConsts.run declared = .ok ([],finalState) := by
  refine Schedule.run listOrder typeSweep ?_
  rw [requestsMatch.2.1]
  exact proof.run requestsMatch.2.2

theorem afterConstants : Check.checkModelInfo subject.1 subject.2 true false =
    Calls.atBodies finalState :=
  assigned.checker.trans (Schedule.continueAt constantPass)

#print axioms constantPass
#print axioms afterConstants
run_cmd Induction.audit ``afterConstants
end F0029.Instance.Case
