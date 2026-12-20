import SemEngine
import SemVerdictControls

/-!
# Which failure is named: controls (#581, #585)

Each fixture puts its failures on the last state of a trace, and `failuresAt` checks which
are there: every slot's verdict, whether the step faults, and whether a deadlock holds. The
Rust engine's report, from `spock check --json`, is written beside each. `engineNames` names the engine's report in every
case. Where the orders agree, the report is certified. Where they disagree, `diagnose`
names another failure and the report is withheld.
-/

namespace SourceSem.EngineControls
open Surface SourceSem SourceSem.Fixtures SourceSem.VerdictControls

/-- The failures present at the last state of a trace: every slot's verdict, whether the
step faults, and whether an enabled deadlock holds there. -/
def failuresAt (g : Graph) (m : String) (tr : List Val) : Option (List Pred × Bool × Bool) :=
  match load g m, tr.getLast? with
  | .ready ctx _, some w =>
    match step ctx w with
    | .done ws fault => some (preds ctx w, fault, ctx.frame.deadlock.enabled && ws.isEmpty)
    | .gap _ => none
  | _, _ => none

def holds : Pred := .verdict .holds
def fails : Pred := .verdict .fails
def faults : Pred := .verdict .faults

def trace (xs : List Int) : List Val := xs.map counter

/-! ## Agreement: the report is certified -/

/-- Two false invariants at x = 2: both orders name the first, `State::small`. Rust:
`State::small` at x = 2. -/
theorem two_false :
    failuresAt orders "two_false" (trace [0, 1, 2]) = some ([fails, fails], false, false) ∧
    engineNames orders "two_false" (trace [0, 1, 2]) (.predicateFalse 0) = true ∧
    agreeAt orders "two_false" (trace [0, 1, 2]) = true ∧
    checkReported orders "two_false" (trace [0, 1, 2]) (.predicateFalse 0) = true ∧
    checkReported orders "two_false" (trace [0, 1, 2]) (.predicateFalse 1) = false := by
  decide +kernel

/-- Two faulting invariants at x = 2: both name the first. Rust: an error evaluating
`State::nonzero`. -/
theorem two_faults :
    failuresAt orders "two_faults" (trace [0, 1, 2]) = some ([faults, faults], false, false) ∧
    checkReported orders "two_faults" (trace [0, 1, 2]) (.predicateFault 0) = true ∧
    checkReported orders "two_faults" (trace [0, 1, 2]) (.predicateFault 1) = false := by
  decide +kernel

/-- A faulting invariant before a false one: both name the fault. Rust: an error evaluating
`State::divides` at x = 2. -/
theorem fault_then_false :
    failuresAt orders "fault_then_false" (trace [0, 1, 2]) = some ([faults, fails], false, false) ∧
    checkReported orders "fault_then_false" (trace [0, 1, 2]) (.predicateFault 0) = true := by
  decide +kernel

/-- A step fault alone. Rust: an error computing the successors at x = 2. -/
theorem step_fault :
    failuresAt orders "step_fault" (trace [0, 5, 2]) = some ([], true, false) ∧
    checkReported orders "step_fault" (trace [0, 5, 2]) .stepFault = true := by
  decide +kernel

/-- A false invariant at a deadlocked state, x = 3: both name the invariant. Rust:
`State::below_three` at x = 3. -/
theorem deadlock_and_false :
    failuresAt orders "deadlock_and_false" (trace [0, 1, 2, 3]) = some ([fails], false, true) ∧
    checkReported orders "deadlock_and_false" (trace [0, 1, 2, 3]) (.predicateFalse 0) = true ∧
    checkReported orders "deadlock_and_false" (trace [0, 1, 2, 3]) .deadlock = false := by
  decide +kernel

/-- A faulting step at a state with no other successor, deadlock enabled: both name the step
fault before the deadlock. Rust: an error computing the successors at x = 1. -/
theorem deadlock_and_step_fault :
    failuresAt orders "deadlock_and_step_fault" (trace [0, 1]) = some ([], true, true) ∧
    checkReported orders "deadlock_and_step_fault" (trace [0, 1]) .stepFault = true ∧
    checkReported orders "deadlock_and_step_fault" (trace [0, 1]) .deadlock = false := by
  decide +kernel

/-- An enabled deadlock alone. Rust: deadlock at x = 3. -/
theorem deadlock_only :
    failuresAt orders "deadlock_only" (trace [0, 1, 2, 3]) = some ([], false, true) ∧
    checkReported orders "deadlock_only" (trace [0, 1, 2, 3]) .deadlock = true := by
  decide +kernel

/-- Duplicate invariants fail together: both name occurrence 0. -/
theorem duplicates :
    failuresAt dupRequests "twice" twice = some ([fails, fails], false, false) ∧
    checkReported dupRequests "twice" twice (.predicateFalse 0) = true ∧
    checkReported dupRequests "twice" twice (.predicateFalse 1) = false := by
  decide +kernel

/-- The lost update: the reported `State::no_lost_update` is certified. -/
theorem lost_update : checkReported lostUpdate "two_procs" twoProcs lost = true := by
  decide +kernel

/-! ## Disagreement: the report is withheld -/

/-- A false invariant before a faulting one. Rust reports `State::small`, slot 0; `diagnose`
names the fault in slot 1. -/
theorem false_then_fault :
    failuresAt orders "false_then_fault" (trace [0, 1, 2]) = some ([fails, faults], false, false) ∧
    engineNames orders "false_then_fault" (trace [0, 1, 2]) (.predicateFalse 0) = true ∧
    checkReplay orders "false_then_fault" (trace [0, 1, 2]) (.predicateFault 1) = true ∧
    agreeAt orders "false_then_fault" (trace [0, 1, 2]) = false ∧
    checkReported orders "false_then_fault" (trace [0, 1, 2]) (.predicateFalse 0) = false ∧
    checkReported orders "false_then_fault" (trace [0, 1, 2]) (.predicateFault 1) = false := by
  decide +kernel

/-- A false invariant beside a faulting step. Rust reports `State::not_two`; `diagnose` names
the step fault. -/
theorem step_fault_and_false :
    failuresAt orders "step_fault_and_false" (trace [0, 5, 2]) = some ([fails], true, false) ∧
    engineNames orders "step_fault_and_false" (trace [0, 5, 2]) (.predicateFalse 0) = true ∧
    checkReplay orders "step_fault_and_false" (trace [0, 5, 2]) .stepFault = true ∧
    agreeAt orders "step_fault_and_false" (trace [0, 5, 2]) = false ∧
    checkReported orders "step_fault_and_false" (trace [0, 5, 2]) (.predicateFalse 0) = false ∧
    checkReported orders "step_fault_and_false" (trace [0, 5, 2]) .stepFault = false := by
  decide +kernel

/-- A faulting invariant beside a faulting step. Rust reports the invariant's fault;
`diagnose` names the step fault. -/
theorem step_fault_and_fault :
    failuresAt orders "step_fault_and_fault" (trace [0, 5, 2]) = some ([faults], true, false) ∧
    engineNames orders "step_fault_and_fault" (trace [0, 5, 2]) (.predicateFault 0) = true ∧
    checkReplay orders "step_fault_and_fault" (trace [0, 5, 2]) .stepFault = true ∧
    agreeAt orders "step_fault_and_fault" (trace [0, 5, 2]) = false ∧
    checkReported orders "step_fault_and_fault" (trace [0, 5, 2]) (.predicateFault 0) = false ∧
    checkReported orders "step_fault_and_fault" (trace [0, 5, 2]) .stepFault = false := by
  decide +kernel

/-- Across states: the engine checks a successor's slots before a later action of its parent
faults. At x = 0 one branch gives x = 1 and the other divides by zero. Rust reports
`State::not_one` on [0, 1]; the semantics' step at x = 0 faults, so that trace does not
replay and the report is withheld. The step fault at x = 0 replays, but it is not the
reported failure. -/
theorem successor_first :
    failuresAt orders "successor_first" (trace [0]) = some ([holds], true, false) ∧
    engineNames orders "successor_first" (trace [0, 1]) (.predicateFalse 0) = true ∧
    checkReplay orders "successor_first" (trace [0, 1]) (.predicateFalse 0) = false ∧
    checkReported orders "successor_first" (trace [0, 1]) (.predicateFalse 0) = false ∧
    checkReported orders "successor_first" (trace [0]) .stepFault = true := by
  decide +kernel

/-- The generated range check is false beside a faulting invariant. Rust reports
`State.x: 0..=3`, the generated slot 0; `diagnose` names the fault in slot 1. -/
theorem range_and_fault :
    failuresAt ordersRange "range_and_fault" (trace [0, 2, 4]) = some ([fails, faults], false, false) ∧
    engineNames ordersRange "range_and_fault" (trace [0, 2, 4]) (.predicateFalse 0) = true ∧
    namesSlot ordersRange "range_and_fault" (.predicateFalse 0) .generated = true ∧
    checkReplay ordersRange "range_and_fault" (trace [0, 2, 4]) (.predicateFault 1) = true ∧
    agreeAt ordersRange "range_and_fault" (trace [0, 2, 4]) = false ∧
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
#print axioms SourceSem.replay_engine
#print axioms SourceSem.checkReported_iff
#print axioms SourceSem.EngineControls.two_false
#print axioms SourceSem.EngineControls.two_faults
#print axioms SourceSem.EngineControls.fault_then_false
#print axioms SourceSem.EngineControls.step_fault
#print axioms SourceSem.EngineControls.deadlock_and_false
#print axioms SourceSem.EngineControls.deadlock_and_step_fault
#print axioms SourceSem.EngineControls.deadlock_only
#print axioms SourceSem.EngineControls.duplicates
#print axioms SourceSem.EngineControls.lost_update
#print axioms SourceSem.EngineControls.false_then_fault
#print axioms SourceSem.EngineControls.step_fault_and_false
#print axioms SourceSem.EngineControls.step_fault_and_fault
#print axioms SourceSem.EngineControls.range_and_fault
#print axioms SourceSem.EngineControls.successor_first
