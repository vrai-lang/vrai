import FamilySlots

namespace F0029.Induction.Run
open Machine Family.Decl TypedTLA Pipeline

set_option maxRecDepth 32768
set_option maxHeartbeats 450000
set_option Elab.async false

def waitingAt (z : Int) : Val :=
  .pair (.map (Parametric.initialMap 2 (.inl (.bool false)))) (.int z)

def readStamp (v : Val) :=
  (familyModel 2).invs.map ((familyModel 2).ev (Model.env v))

theorem stampReadings :
    readStamp (waitingAt 0) = [.ok (.bool true),.ok (.bool true)] ∧
    readStamp (waitingAt 1) = [.ok (.bool true),.ok (.bool true)] ∧
    readStamp (waitingAt 2) = [.ok (.bool false),.ok (.bool true)] ∧
    readStamp (waitingAt (-1)) = [.ok (.bool false),.ok (.bool true)] ∧
    readStamp (.pair (.map []) (.int 1)) = [.ok (.bool true),.err] ∧
    readStamp (.bool false) = [.err,.err] := by
  constructor
  · kernel_rfl
  exact ⟨by kernel_rfl,by kernel_rfl,by kernel_rfl,by kernel_rfl,by kernel_rfl⟩

#print axioms stampReadings
run_cmd audit ``stampReadings
end F0029.Induction.Run
