import FamilyPreparedSafe
import FamilyPreparedCases

namespace F0029.Induction.Run

set_option maxRecDepth 32768
set_option maxHeartbeats 1200000
set_option Elab.async false

open Machine Family.Decl TypedTLA Pipeline

namespace Control

theorem earlyExcluded :
    ¬ Reachable (familyModel 3).Init (familyModel 3).Next prematureState := by
  intro path
  have safe := (productionIff 3 (by decide)).mpr (sourceSafe 3 (by decide))
  have holds := (safe.2 _ path).2.1 (preparedTm 3).e (List.Mem.tail _ (.head _))
  rw [prematureReadings.2.2] at holds
  contradiction

def abortedState : Val :=
  .pair (.map (Parametric.initialMap 3 (.inr (.inr (.inr (.bool false))))))
    (.pair (.inr (.bool false)) (.pair (.set []) (.set [.inr (.inr (.bool false))])))

def successors (v : Val) := (familyModel 3).evA (Model.env v) (familyModel 3).next

/-- The initial state only enables global abort and two actions per manager.
After every manager aborts, three independent receives leave the same state.
An invalid record faults instead of silently becoming a deadlock. -/
theorem outcomeControls :
    (successors (starting 3)).1.length = 7 ∧
    (successors (starting 3)).2 = false ∧
    successors abortedState = ([abortedState,abortedState,abortedState],false) ∧
    successors (.bool false) = ([],true) ∧
    (familyModel 3).invs.map ((familyModel 3).ev (Model.env (.bool false))) =
      [.err,.err,.err,.err] := by
  exact ⟨by kernel_rfl,by kernel_rfl,by kernel_rfl,by kernel_rfl,by kernel_rfl⟩

end Control

#print axioms Control.earlyExcluded
run_cmd audit ``Control.earlyExcluded
#print axioms Control.outcomeControls
run_cmd audit ``Control.outcomeControls
end F0029.Induction.Run
