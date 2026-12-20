import FamilySlots

namespace F0029.Induction.Run

set_option maxRecDepth 32768
set_option maxHeartbeats 1200000
set_option Elab.async false

open Machine Family.Decl TypedTLA Pipeline

/-- The manager map and vote set are unchanged. Only the coordinator and
the commit message change in the first successor. -/
def prematureState : Val :=
  .pair (.map (Parametric.initialMap 3 (.inl (.bool false))))
    (.pair (.inr (.bool true)) (.pair (.set []) (.set [.inr (.inl (.bool false))])))

/-- The second occurrence is a genuine Boolean violation. The consistency
check and the other two user requests all pass on exactly this state. -/
theorem prematureReadings :
    (familyFull 3).invNames = ["consistent","all_prepared","decision","votes"] ∧
    (familyModel 3).invs.map ((familyModel 3).ev (Model.env prematureState)) =
      [.ok (.bool true),.ok (.bool false),.ok (.bool true),.ok (.bool true)] ∧
    (familyModel 3).ev (Model.env prematureState) (preparedTm 3).e =
      .ok (.bool false) := ⟨by kernel_rfl,by kernel_rfl,by kernel_rfl⟩

#print axioms prematureReadings
run_cmd audit ``prematureReadings
end F0029.Induction.Run
