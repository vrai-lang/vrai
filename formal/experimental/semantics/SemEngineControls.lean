import SemEngine
import SemVerdictControls

/-!
# Which failure is named: controls (#581, #585)

Each fixture puts several failures on one state, and the Rust engine's report, from
`spock check --json`, is written beside it. `engineNames` names the engine's report in every
case. Where the orders agree, the report is certified. Where they disagree, `diagnose`
names another failure and the report is withheld.
-/

namespace SourceSem.EngineControls
open Surface SourceSem SourceSem.Fixtures SourceSem.VerdictControls

/-- The orders agree at the last state of a trace. -/
def agreeAt (g : Graph) (m : String) (tr : List Val) : Bool :=
  match load g m, tr.getLast? with
  | .ready ctx _, some w =>
    match step ctx w with
    | .done _ fault => ordersAgree (preds ctx w) fault
    | .gap _ => false
  | _, _ => false

def trace (xs : List Int) : List Val := xs.map counter

/-! ## Agreement: the report is certified -/

/-- Two false invariants: both name the first, `State::tiny`. Rust: `State::tiny` at x = 1. -/
theorem two_false : checkReported orders "two_false" (trace [0, 1]) (.predicateFalse 0) = true ∧
    agreeAt orders "two_false" (trace [0, 1]) = true := by decide +kernel

/-- A faulting invariant before a false one: both name the fault. Rust: an error evaluating
`State::divides` at x = 2. -/
theorem fault_then_false :
    checkReported orders "fault_then_false" (trace [0, 1, 2]) (.predicateFault 0) = true := by
  decide +kernel

/-- A step fault alone. Rust: an error computing the successors at x = 2. -/
theorem step_fault : checkReported orders "step_fault" (trace [0, 5, 2]) .stepFault = true := by
  decide +kernel

/-- A false invariant at a state with no successors: both name the invariant. Rust:
`State::small` at x = 2. -/
theorem deadlock_and_false :
    checkReported orders "deadlock_and_false" (trace [0, 1, 2]) (.predicateFalse 0) = true := by
  decide +kernel

/-- An enabled deadlock alone. Rust: deadlock at x = 3. -/
theorem deadlock_only : checkReported orders "deadlock_only" (trace [0, 1, 2, 3]) .deadlock = true := by
  decide +kernel

/-- Duplicate invariants fail together: both name occurrence 0. -/
theorem duplicates : checkReported dupRequests "twice" twice (.predicateFalse 0) = true ∧
    checkReported dupRequests "twice" twice (.predicateFalse 1) = false := by decide +kernel

/-- The lost update: the reported `State::no_lost_update` is certified. -/
theorem lost_update : checkReported lostUpdate "two_procs" twoProcs lost = true := by
  decide +kernel

/-! ## Disagreement: the report is withheld -/

/-- A false invariant before a faulting one. Rust reports `State::small`, slot 0; `diagnose`
names the fault in slot 1. -/
theorem false_then_fault :
    engineNames orders "false_then_fault" (trace [0, 1, 2]) (.predicateFalse 0) = true ∧
    checkReplay orders "false_then_fault" (trace [0, 1, 2]) (.predicateFault 1) = true ∧
    agreeAt orders "false_then_fault" (trace [0, 1, 2]) = false ∧
    checkReported orders "false_then_fault" (trace [0, 1, 2]) (.predicateFalse 0) = false ∧
    checkReported orders "false_then_fault" (trace [0, 1, 2]) (.predicateFault 1) = false := by
  decide +kernel

/-- A false invariant beside a step fault. Rust reports `State::not_two`; `diagnose` names
the step fault. -/
theorem step_fault_and_false :
    engineNames orders "step_fault_and_false" (trace [0, 5, 2]) (.predicateFalse 0) = true ∧
    checkReplay orders "step_fault_and_false" (trace [0, 5, 2]) .stepFault = true ∧
    agreeAt orders "step_fault_and_false" (trace [0, 5, 2]) = false ∧
    checkReported orders "step_fault_and_false" (trace [0, 5, 2]) (.predicateFalse 0) = false ∧
    checkReported orders "step_fault_and_false" (trace [0, 5, 2]) .stepFault = false := by
  decide +kernel

/-- The generated range check fails beside a faulting invariant. Rust reports
`State.x: 0..=3`, the generated slot 0; `diagnose` names the fault in slot 1. -/
theorem range_and_fault :
    engineNames ordersRange "range_and_fault" (trace [0, 2, 4]) (.predicateFalse 0) = true ∧
    namesSlot ordersRange "range_and_fault" (.predicateFalse 0) .generated = true ∧
    checkReplay ordersRange "range_and_fault" (trace [0, 2, 4]) (.predicateFault 1) = true ∧
    checkReported ordersRange "range_and_fault" (trace [0, 2, 4]) (.predicateFalse 0) = false ∧
    checkReported ordersRange "range_and_fault" (trace [0, 2, 4]) (.predicateFault 1) = false := by
  decide +kernel

end SourceSem.EngineControls

#print axioms SourceSem.firstFailing_none
#print axioms SourceSem.picks_agree_iff
#print axioms SourceSem.orders_agree_iff
#print axioms SourceSem.engine_none_iff
#print axioms SourceSem.checkReported_sound
#print axioms SourceSem.reported_agree
#print axioms SourceSem.EngineControls.two_false
#print axioms SourceSem.EngineControls.fault_then_false
#print axioms SourceSem.EngineControls.step_fault
#print axioms SourceSem.EngineControls.deadlock_and_false
#print axioms SourceSem.EngineControls.deadlock_only
#print axioms SourceSem.EngineControls.duplicates
#print axioms SourceSem.EngineControls.lost_update
#print axioms SourceSem.EngineControls.false_then_fault
#print axioms SourceSem.EngineControls.step_fault_and_false
#print axioms SourceSem.EngineControls.range_and_fault
