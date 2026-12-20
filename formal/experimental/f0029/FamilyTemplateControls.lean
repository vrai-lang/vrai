import FamilyTemplate

namespace F0029.Family.Template.Control
open TypedTLA

-- One failing branch among three returns, including a duplicate.
def yes : Action := .ret (.boolLit true)
def no : Action := .ret (.boolLit false)
def fault : Action := .ret (.var "missing")
def flat : Action := .any [yes,fault,no,yes]
def nested : Action := .any [yes,.any [fault,.any [no,yes]]]
def observe := evalActionM machineCfg (fun _ => none)

/-- Changing only the bracketing works. Swapping returns, dropping the
duplicate or suppressing the fault leaves a detectable difference. -/
theorem mixedChoice :
    checkAction machineCfg [] nested flat = true ∧
    observe nested = ([.bool true,.bool false,.bool true],true) ∧
    observe flat = observe nested ∧
    checkAction machineCfg [] nested (.any [no,fault,yes,yes]) = false ∧
    checkAction machineCfg [] nested (.any [yes,fault,no]) = false ∧
    checkAction machineCfg [] nested (.any [yes,no,yes]) = false ∧
    observe (.any [yes,no,yes]) = ((observe nested).1,false) := by
  exact ⟨by kernel_rfl,by kernel_rfl,by kernel_rfl,by kernel_rfl,
    by kernel_rfl,by kernel_rfl,by kernel_rfl⟩

#print axioms mixedChoice
run_cmd Induction.audit ``mixedChoice
end F0029.Family.Template.Control
