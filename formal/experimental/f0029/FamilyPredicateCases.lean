import FamilyComponents
import FamilySamples

namespace F0029.Induction.Run
open Pipeline TypedTLA Sample

set_option maxRecDepth 32768
set_option maxHeartbeats 2000000
set_option Elab.async false

def observeTwo (v : Val) := evalM Surface.elabCfg .empty (Model.env v) (goalTm 2).e

/-- A missing row after a false conjunct is skipped. If the first row
passes, the same missing row must fault. -/
theorem predicateCases :
    observeTwo complete = .ok (.bool true) ∧
    observeTwo blocked = .ok (.bool false) ∧
    observeTwo (recordValue [(.atom 0,sent)] []) = .ok (.bool false) ∧
    observeTwo (recordValue partialRows []) = .err := by
  exact ⟨by kernel_rfl,by kernel_rfl,by kernel_rfl,by kernel_rfl⟩

#print axioms predicateCases
run_cmd audit ``predicateCases
end F0029.Induction.Run
