import SemCheck
import SemFixtures

/-!
# Discriminating controls for the source semantics (#531)

Each control pins the exact observation of a fixture model and names the plausible wrong
semantics it rules out. Where two fixtures differ only in order, both are pinned and their
observations are proved distinct, so a semantics that ignores the order fails one of them.
Every observation is computed by the kernel from the quoted source graph.
-/

namespace SourceSem.Controls
open Fixtures

set_option maxRecDepth 8192

def st (x : Int) : Val := .record "State" ["x"] (.ofList [.int x])

/-! ## Fault before and after a guard -/

/-- A faulting guard ahead of `require false` faults. Rules out evaluating guards lazily or
treating any disabled branch as silent. -/
theorem fault_before_guard :
    observe guards "fault_before" (st 0) = some (.done [] true, []) := by decide +kernel

/-- A false guard ahead of the faulting one disables the branch with no fault. Rules out
reporting a fault for any faulting subexpression of the body, whatever runs first. -/
theorem fault_after_guard :
    observe guards "fault_after" (st 0) = some (.done [] false, []) := by decide +kernel

theorem guard_order_observable :
    observe guards "fault_before" (st 0) ≠ observe guards "fault_after" (st 0) := by
  rw [fault_before_guard, fault_after_guard]; decide

/-- A faulting `let` faults the branch even though its value only reaches the result. -/
theorem fault_in_let :
    observe guards "fault_let" (st 0) = some (.done [] true, []) := by decide +kernel

/-- A faulting branch beside a succeeding one keeps both the successor and the fault. Rules
out a successor relation that loses the error, and one that discards the successor. -/
theorem fault_beside_success :
    observe guards "beside" (st 0) = some (.done [st 1] true, []) := by decide +kernel

theorem fault_beside_is_step_fault :
    diagnoseAt guards "beside" (st 0) = some (.ok (some .stepFault)) := by decide +kernel

/-! ## Successor order and multiplicity -/

/-- Arms enumerate in source order. Rules out reversed or sorted arm order. -/
theorem arm_order :
    observe guards "ordered" (st 0) = some (.done [st 1, st 2] false, []) := by decide +kernel

/-- A literal set domain enumerates in canonical value order, not written order: `{2, 0}`
gives 0 first. -/
theorem set_domain_order :
    observe guards "set_order" (st 0) = some (.done [st 0, st 2] false, []) := by decide +kernel

/-- An atom domain enumerates in the order the model lists its labels, here `{b, a}`, not
by label text. -/
theorem atom_domain_order :
    observe atoms "listed" (.record "State" ["m"] (.ofList [.map (.ofList [.atom "D" 0, .atom "D" 1]) (.ofList [.int 0, .int 0])])) =
      some (.done [.record "State" ["m"] (.ofList [.map (.ofList [.atom "D" 0, .atom "D" 1]) (.ofList [.int 1, .int 0])]),
                   .record "State" ["m"] (.ofList [.map (.ofList [.atom "D" 0, .atom "D" 1]) (.ofList [.int 0, .int 1])])] false,
            [.holds]) := by decide +kernel

/-- Duplicate candidates are kept in the raw observation, including one equal only after
evaluation. The successor set keeps the first occurrence. -/
theorem duplicate_candidates :
    observe guards "twice" (st 0) = some (.done [st 0, st 0, st 0] false, []) := by decide +kernel

theorem duplicate_successors_merge :
    (match load guards "twice" with
      | .ready ctx _ => some (successors ctx (st 0))
      | _ => none) = some [st 0] := by decide +kernel

/-! ## Initialization -/

/-- A faulting init arm faults initialization although another arm succeeds. Rules out
dropping the faulting arm, which would start at `x = 0`. -/
theorem init_fault : (load initial "init_fault").obs = .stop .initFault := by decide +kernel

/-- An init that yields no state is an empty start set, distinct from an init fault. -/
theorem init_empty : (load initial "init_empty").obs = .stop .emptyStart := by decide +kernel

/-- Duplicate starts merge, keeping the first occurrence. -/
theorem init_duplicates : (load initial "init_twice").obs = .ready [st 0, st 1] := by decide +kernel

/-! ## Load order -/

/-- An unused constant that divides by zero fails before a false assumption. -/
theorem unused_constant_first :
    (load loadOrder "unused_fault").obs = .stop (.constantFault "A") := by decide +kernel

/-- Repairing the constant exposes the false assumption. -/
theorem repaired_assumption :
    (load loadOrder "repaired").obs = .stop (.assumptionRejected 0) := by decide +kernel

/-- Constants run in dependency order: `A = B / 0` needs `B = 1 / 0`, so `B` faults first.
Rules out declaration order, which reports `A`. -/
theorem dependency_order :
    (load loadOrder "dependency").obs = .stop (.constantFault "B") := by decide +kernel

/-- Assumptions run in list order, false before faulting ... -/
theorem false_before_fault :
    (load loadOrder "false_first").obs = .stop (.assumptionRejected 1) := by decide +kernel

/-- ... and faulting before false. -/
theorem fault_before_false :
    (load loadOrder "fault_first").obs = .stop (.assumptionFault 1) := by decide +kernel

/-- Negating the minimum integer overflows (#524). -/
theorem negated_minimum :
    (load loadOrder "negated_minimum").obs = .stop (.constantFault "A") := by decide +kernel

/-! ## Predicate slots and deadlock -/

/-- The generated bound is slot 0, then requests in order with duplicates. -/
theorem slots_hold : observe predSlots "slots" (st 0) = some (.done [st 2] false, [.holds, .holds, .holds, .holds]) := by
  decide +kernel

theorem slots_at_two :
    observe predSlots "slots" (st 2) = some (.done [st 4] false, [.holds, .fails, .fails, .fault]) := by
  decide +kernel

/-- A fault in slot 3 outranks the false slots 1 and 2. Rules out reporting the lowest
failing slot of either kind. -/
theorem fault_outranks_false :
    diagnoseAt predSlots "slots" (st 2) = some (.ok (some (.predicateFault 3))) := by decide +kernel

/-- Outside its bound, the generated check fails in slot 0, ahead of the requests. -/
theorem generated_first :
    diagnoseAt predSlots "slots" (st 4) = some (.ok (some (.predicateFalse 0))) := by decide +kernel

theorem slots_violation : Violation predSlots "slots" [st 2, st 0] (.predicateFault 3) :=
  checkViolation_sound (by decide +kernel)

/-- With deadlock checking on by default, a state with no successor fails. -/
theorem deadlock_on : Violation guards "deadlock_on" [st 1, st 0] .deadlock :=
  checkViolation_sound (by decide +kernel)

/-- With `deadlock = false` the same system is safe. -/
theorem deadlock_off : Safe guards "deadlock_off" :=
  checkSafe_sound (S := [st 0, st 1]) (by decide +kernel)

/-! ## An integration witness: the lost update -/

theorem one_proc_safe : Safe lostUpdate "one_proc" :=
  checkSafe_sound (S := reach lostUpdate "one_proc" 16) (by decide +kernel)

theorem one_proc_states : (reach lostUpdate "one_proc" 16).length = 3 := by decide +kernel

theorem two_procs_violation :
    ∃ tr, Violation lostUpdate "two_procs" tr (.predicateFalse 0) :=
  ⟨_, checkViolation_sound (tr := findTrace lostUpdate "two_procs" 64) (by decide +kernel)⟩

#print axioms fault_before_guard
#print axioms fault_after_guard
#print axioms guard_order_observable
#print axioms fault_in_let
#print axioms fault_beside_success
#print axioms fault_beside_is_step_fault
#print axioms arm_order
#print axioms set_domain_order
#print axioms atom_domain_order
#print axioms duplicate_candidates
#print axioms duplicate_successors_merge
#print axioms init_fault
#print axioms init_empty
#print axioms init_duplicates
#print axioms unused_constant_first
#print axioms repaired_assumption
#print axioms dependency_order
#print axioms false_before_fault
#print axioms fault_before_false
#print axioms negated_minimum
#print axioms slots_hold
#print axioms slots_at_two
#print axioms fault_outranks_false
#print axioms generated_first
#print axioms slots_violation
#print axioms deadlock_on
#print axioms deadlock_off
#print axioms one_proc_safe
#print axioms one_proc_states
#print axioms two_procs_violation

end SourceSem.Controls
