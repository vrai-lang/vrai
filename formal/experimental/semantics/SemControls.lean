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

def natZero : Val :=
  .record "State" ["a"] (.ofList [.map (.ofList [.atom "D" 0, .atom "D" 1]) (.ofList [.int 0, .int 0])])

abbrev H := Pred.verdict .holds
abbrev F := Pred.verdict .fails
abbrev X := Pred.verdict .faults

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
by label text, and the constant bound to the named atom `a` is that domain's second atom:
the first successor adds 1 at `b`, the second adds 10 at `a`. -/
theorem atom_domain_order :
    observe atoms "listed" (.record "State" ["m"] (.ofList [.map (.ofList [.atom "D" 0, .atom "D" 1]) (.ofList [.int 0, .int 0])])) =
      some (.done [.record "State" ["m"] (.ofList [.map (.ofList [.atom "D" 0, .atom "D" 1]) (.ofList [.int 1, .int 0])]),
                   .record "State" ["m"] (.ofList [.map (.ofList [.atom "D" 0, .atom "D" 1]) (.ofList [.int 0, .int 10])])] false,
            [H]) := by decide +kernel

/-- Duplicate candidates are kept in the raw observation, including one equal only after
evaluation. The successor set keeps the first occurrence. -/
theorem duplicate_candidates :
    observe guards "twice" (st 0) = some (.done [st 1, st 0, st 1] false, []) := by decide +kernel

/-- Rules out keeping the last occurrence, which gives `[0, 1]`. -/
theorem duplicate_successors_merge :
    (match load guards "twice" with
      | .ready ctx _ => some (successors ctx (st 0))
      | _ => none) = some [st 1, st 0] := by decide +kernel

/-! ## Initialization -/

/-- A faulting init arm faults initialization although another arm succeeds. Rules out
dropping the faulting arm, which would start at `x = 0`. -/
theorem init_fault : (load initial "init_fault").obs = .stop .initFault := by decide +kernel

/-- An init that yields no state is an empty start set, distinct from an init fault. -/
theorem init_empty : (load initial "init_empty").obs = .stop .emptyStart := by decide +kernel

/-- Duplicate starts merge, keeping the first occurrence: `0, 1, 0` starts at `[0, 1]`, not
the keep-last `[1, 0]`. -/
theorem init_duplicates : (load initial "init_twice").obs = .ready [st 0, st 1] := by decide +kernel

/-! ## Load order -/

/-- An unused constant that divides by zero fails before a false assumption. -/
theorem unused_constant_first :
    (load loadOrder "unused_fault").obs = .stop (.binding "A" 0) := by decide +kernel

/-- Repairing the constant exposes the false assumption. -/
theorem repaired_assumption :
    (load loadOrder "repaired").obs = .stop (.assumptionFalse 0) := by decide +kernel

/-- Constants run in dependency order: `A = B / 0` needs `B = 1 / 0`, so `B` faults first.
Rules out declaration order, which reports `A`. -/
theorem dependency_order :
    (load loadOrder "dependency").obs = .stop (.binding "B" 1) := by decide +kernel

/-- Assumptions run in list order, false before faulting ... -/
theorem false_before_fault :
    (load loadOrder "false_first").obs = .stop (.assumptionFalse 1) := by decide +kernel

/-- ... and faulting before false. -/
theorem fault_before_false :
    (load loadOrder "fault_first").obs = .stop (.assumptionFault 1) := by decide +kernel

/-- Negating the minimum integer overflows (#524). -/
theorem negated_minimum :
    (load loadOrder "negated_minimum").obs = .stop (.binding "A" 0) := by decide +kernel

/-! ## Predicate slots and deadlock -/

/-- The generated bound is slot 0, then requests in order with duplicates. -/
theorem slots_hold : observe predSlots "slots" (st 0) = some (.done [st 2] false, [H, H, H, H]) := by
  decide +kernel

theorem slots_at_two :
    observe predSlots "slots" (st 2) = some (.done [st 4] false, [H, F, F, X]) := by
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

/-! ## Arithmetic and evaluation order -/

theorem div_toward_zero : div (-7) 2 = .ok (.int (-3)) := by decide
theorem rem_toward_zero : rem (-7) 2 = .ok (.int (-1)) := by decide
theorem rem_minimum : rem minI64 (-1) = .ok (.int 0) := by decide
theorem div_minimum : div minI64 (-1) = .fault := by decide
theorem add_overflow : add maxI64 1 = .fault := by decide

/-- `&&` short-circuits left to right: a false left side hides a faulting right side ... -/
theorem false_and_fault : (load exprs "false_and_fault").obs = .ready [st 0] := by decide +kernel

/-- ... and a faulting left side faults. -/
theorem fault_and_false : (load exprs "fault_and_false").obs = .stop (.binding "A" 0) := by decide +kernel

/-- `all` stops at the first false element in canonical order, before a later fault ... -/
theorem all_false_first : (load exprs "all_false_first").obs = .ready [st 0] := by decide +kernel

/-- ... and a fault at an earlier element is a fault, not false. -/
theorem all_fault_first : (load exprs "all_fault_first").obs = .stop (.binding "A" 0) := by decide +kernel

/-- Arguments are evaluated although the callee ignores them. -/
theorem ignored_argument : (load exprs "ignored_argument").obs = .stop (.binding "B" 1) := by decide +kernel

/-- A block returning the negated minimum overflows (#531, #524). -/
theorem block_negated_minimum :
    (load exprs "block_negated_minimum").obs = .stop (.binding "B" 1) := by decide +kernel

/-- Storing a negative into a `Nat` field is a step fault. -/
def natSt (n : Int) : Val := .record "State" ["n"] (.ofList [.int n])

theorem nat_store : observe Fixtures.nat "countdown" (natSt 1) = some (.done [natSt 0] false, []) := by decide +kernel
theorem nat_negative : observe Fixtures.nat "countdown" (natSt 0) = some (.done [] true, []) := by decide +kernel

/-! ## Literal range aliases and set union -/

/-- The rule of the gap a diagnosis reports, if it is a construct gap. -/
def gapRule : Option (Res (Option Failure)) → Option String
  | some (.gap (.construct r _)) => some r
  | _ => none

/-- `type R = 1..3` is exclusive: a binder over `R` takes 1 and 2. Rules out reading the
alias as inclusive (adds 4) or from 0 (adds 1). -/
theorem alias_domain : observe widen "aliases" (st 2) =
    some (.done [st 2, st 3] false, [H, H, H, H]) := by decide +kernel

/-- The alias bound is the generated check: 3 is outside `1..3`, so slot 0 fails first. -/
theorem alias_upper_bound :
    diagnoseAt widen "aliases" (st 3) = some (.ok (some (.predicateFalse 0))) := by decide +kernel

/-- Union deduplicates: `{0, 1} | {1, 2}` has 3 elements (slot 1 holds), and a faulting
left or right operand faults (slots 2 and 3). -/
theorem union_slots :
    observe widen "aliases" (st 1) = some (.done [st 2, st 3] false, [H, H, X, X]) := by decide +kernel

theorem union_fault : diagnoseAt widen "aliases" (st 1) = some (.ok (some (.predicateFault 2))) := by
  decide +kernel

theorem union_violation : Violation widen "aliases" [st 1] (.predicateFault 2) :=
  checkViolation_sound (by decide +kernel)

/-- Set intersection, set difference and a computed range endpoint are typed gaps. -/
theorem intersection_gap : gapRule (diagnoseAt widen "intersect" (st 1)) = some "set intersection" := by
  decide +kernel
theorem difference_gap : gapRule (diagnoseAt widen "difference" (st 1)) = some "set difference" := by
  decide +kernel
/-- A computed alias endpoint stops loading with a gap, whether or not the alias is used. -/
theorem computed_endpoint_gap :
    (match (load computed "computed").obs with
      | .gap (.construct r _) => some r
      | _ => none) = some "range bounds" := by decide +kernel

/-! ## Review regressions -/

/-- Lowering a `Map<D, Nat>` entry below zero faults even in a transient `update`, while the
nonnegative twin is clean. -/
theorem nat_table_update :
    observe natmap "minus" natZero = some (.done [] true, []) ∧
    observe natmap "plus" natZero = some (.done [natZero, natZero] false, []) := by decide +kernel

def isBoundFault : LoadObs → Bool
  | .stop (.boundFault _) => true
  | _ => false

/-- A range bound computed by negating the minimum overflows at load. -/
theorem negated_bound : isBoundFault (load negbound "negated").obs = true := by decide +kernel

/-- An exclusive bound at the minimum has no predecessor, so loading faults. -/
theorem predecessor_bound : isBoundFault (load predbound "predecessor").obs = true := by decide +kernel

/-- A bound in a variant payload is the generated slot 0. -/
def busy (k : Int) : Val := .record "State" ["m"] (.ofList [.ctor "Mode" 1 (.ofList [.int k])])
def idle : Val := .record "State" ["m"] (.ofList [.ctor "Mode" 0 .nil])

theorem payload_slot :
    observe variant "payload" (busy 1) = some (.done [busy 3, idle] false, [H, H]) := by decide +kernel

theorem payload_violation : Violation variant "payload" [busy 3, busy 1] (.predicateFalse 0) :=
  checkViolation_sound (by decide +kernel)

/-- An unsupported method is the same gap whether or not an argument would fault: support
is decided before operands run. -/
theorem method_gap_first :
    gapRule (diagnoseAt method "faulting" (st 0)) = some "method" ∧
    gapRule (diagnoseAt method "clean" (st 0)) = some "method" := by decide +kernel

/-! ## Recheck regressions -/

/-- A `Map<D, Nat>` table keeps its check when bound to a typed local or returned by a
typed helper, so the negative transient update faults on both paths. -/
theorem nat_table_paths :
    observe natmap "let_minus" natZero = some (.done [] true, []) ∧
    observe natmap "helper_minus" natZero = some (.done [] true, []) := by decide +kernel

theorem nat_table_paths_violation :
    Violation natmap "let_minus" [natZero] .stepFault ∧
    Violation natmap "helper_minus" [natZero] .stepFault :=
  ⟨checkViolation_sound (by decide +kernel), checkViolation_sound (by decide +kernel)⟩

/-- A sequence method never dispatches to a state helper of the same name. -/
theorem method_receiver_agrees :
    gapRule (diagnoseAt method "collide" (st 0)) = some "method" := by decide +kernel

/-- Conditional set operands of `-` are a gap even when the selected branch faults. -/
theorem conditional_difference_gap :
    gapRule (diagnoseAt widen "cond_difference" (st 1)) = some "set difference" := by
  decide +kernel

/-! ## Static Nat and support regressions -/

def natB (b : Bool) : Val :=
  .record "State" ["a", "b"]
    (.ofList [.map (.ofList [.atom "D" 0, .atom "D" 1]) (.ofList [.int 0, .int 0]), .bool b])

/-- A `Map<D, Nat>` first branch makes the `if` a `Map<D, Nat>`: the update checks its value
although the other branch is taken, in a predicate and through an untyped `let`. -/
theorem nat_first_branch :
    diagnoseAt natif "nat_first" (natB false) = some (.ok (some (.predicateFault 0))) := by
  decide +kernel

theorem nat_first_branch_violation : Violation natif "nat_first" [natB false] (.predicateFault 0) :=
  checkViolation_sound (by decide +kernel)

theorem nat_first_let : Violation natif "let_then" [natB false] .stepFault :=
  checkViolation_sound (by decide +kernel)

/-- An unchecked first branch makes the `if` an `Int` table, even when the `Map<D, Nat>`
branch is taken: no fault, and the model is safe over both states. -/
theorem int_first_branch : Safe natif "int_first" :=
  checkSafe_sound (S := [natB false, natB true]) (by decide +kernel)

/-- A sequence `update` is a gap before its faulting operand runs. `++` on sequences is read
(for the effects pilot's handlers): its faulting operand faults the slot and the clean one
holds, as the Rust engine reports (`concat` faults, `concat_clean` is ok). -/
theorem sequence_operators :
    diagnoseAt builtins "concat" (st 0) = some (.ok (some (.predicateFault 0))) ∧
    diagnoseAt builtins "concat_clean" (st 0) = some (.ok none) ∧
    gapRule (diagnoseAt builtins "seq_update" (st 0)) = some "method" := by decide +kernel

/-- `^`, `<<` and `>>` apply only to fixed-width integers. The slice reads neither, so each
model of `bits.spock` is a gap at load, where the Rust engine faults dividing by zero inside
the operand: no verdict is given. -/
theorem bit_operators_gap :
    ["xor", "shl", "shr"].all (fun m => match load bits m with | .gap _ => true | _ => false) = true := by
  decide +kernel

/-! ## Declared types meeting values -/

/-- A constant crosses its declared type at load: a negative value in a `Nat` position of a
set, table or sequence constant, or a value outside a range constant's type, stops loading at
the binding. A constant within its type loads. -/
theorem constants_checked :
    (load consts "set_nat").obs = .stop (.binding "S" 1) ∧
    (load consts "map_nat").obs = .stop (.binding "M" 2) ∧
    (load consts "seq_nat").obs = .stop (.binding "Q" 3) ∧
    (load consts "range").obs = .stop (.binding "B" 4) := by decide +kernel

theorem constants_within : Safe consts "fine" := checkSafe_sound (S := [st 0]) (by decide +kernel)

def bst : Val := .record "State" ["x", "s"] (.ofList [.int 0, .set (.ofList [.int 0])])

/-- `Nat` positions are checked where a parameter, a `let` annotation, a helper result or a
state field receives a value; range bounds are not checked at the first three, as in the
Rust engine, and a state field's are the generated slot. -/
theorem nat_positions_checked :
    Violation boundaries "param_nats" [bst] (.predicateFault 0) ∧
    Violation boundaries "let_nats" [bst] (.predicateFault 0) ∧
    Violation boundaries "result_nats" [bst] (.predicateFault 0) ∧
    (load boundaries "field_nats").obs = .stop .initFault :=
  ⟨checkViolation_sound (by decide +kernel), checkViolation_sound (by decide +kernel),
    checkViolation_sound (by decide +kernel), by decide +kernel⟩

theorem ranges_unchecked :
    Safe boundaries "param_range" ∧ Safe boundaries "let_range" ∧ Safe boundaries "result_range" :=
  ⟨checkSafe_sound (S := [bst]) (by decide +kernel), checkSafe_sound (S := [bst]) (by decide +kernel),
    checkSafe_sound (S := [bst]) (by decide +kernel)⟩

/-! ## One control per position the engine's `Plan` checks -/

/-- A range leaf outside its bounds stops loading at the constant, wherever it sits: a map
key, a map value, a set element, a sequence element, a variant payload, a record field; and
a negative `Nat` map key stops it while the constant is evaluated. -/
theorem plan_positions :
    (load plan "map_key").obs = .stop (.binding "K" 1) ∧
    (load plan "map_value").obs = .stop (.binding "V" 2) ∧
    (load plan "set_elem").obs = .stop (.binding "E" 3) ∧
    (load plan "seq_elem").obs = .stop (.binding "Q" 4) ∧
    (load plan "payload").obs = .stop (.binding "P" 5) ∧
    (load plan "field").obs = .stop (.binding "F" 6) ∧
    (load plan "nat_key").obs = .stop (.binding "NK" 7) := by decide +kernel

theorem plan_within :
    Safe plan "fine" := checkSafe_sound (S := [.record "State" ["x", "n"] (.ofList [.int 0, .int 0])])
      (by decide +kernel)

/-! ## Record literals -/

def loadGapRule (l : Loaded) : Option String :=
  match l.obs with
  | .gap (.construct r _) => some r
  | _ => none

def xy (x y : Int) : Val := .record "State" ["x", "y"] (.ofList [.int x, .int y])

/-- A field written twice, an undeclared field and a missing field without a spread are
gaps, also in an action no model reaches, as the Rust checker rejects the file; so is a
literal of another record. A spread supplies the fields not written. -/
theorem record_literals :
    loadGapRule (load rec_twice "m") = some "field given twice" ∧
    loadGapRule (load rec_unknown "m") = some "unknown field" ∧
    loadGapRule (load rec_missing "m") = some "missing field" ∧
    loadGapRule (load rec_unreached "m") = some "field given twice" ∧
    loadGapRule (load rec_other "m") = some "record type" := by decide +kernel

theorem record_spread : Safe rec_spread "m" :=
  checkSafe_sound (S := [xy 0 0, xy 1 0]) (by decide +kernel)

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
#print axioms div_toward_zero
#print axioms rem_toward_zero
#print axioms rem_minimum
#print axioms div_minimum
#print axioms add_overflow
#print axioms false_and_fault
#print axioms fault_and_false
#print axioms all_false_first
#print axioms all_fault_first
#print axioms ignored_argument
#print axioms block_negated_minimum
#print axioms nat_store
#print axioms nat_negative
#print axioms alias_domain
#print axioms alias_upper_bound
#print axioms union_slots
#print axioms union_fault
#print axioms union_violation
#print axioms intersection_gap
#print axioms difference_gap
#print axioms computed_endpoint_gap
#print axioms nat_table_update
#print axioms negated_bound
#print axioms predecessor_bound
#print axioms payload_slot
#print axioms payload_violation
#print axioms method_gap_first
#print axioms nat_table_paths
#print axioms nat_table_paths_violation
#print axioms method_receiver_agrees
#print axioms conditional_difference_gap
#print axioms support_first
#print axioms support_covers
#print axioms nat_first_branch
#print axioms nat_first_branch_violation
#print axioms nat_first_let
#print axioms int_first_branch
#print axioms sequence_operators
#print axioms bit_operators_gap
#print axioms constants_checked
#print axioms constants_within
#print axioms nat_positions_checked
#print axioms ranges_unchecked
#print axioms plan_positions
#print axioms plan_within
#print axioms checkValue_fits
#print axioms record_literals
#print axioms record_spread

end SourceSem.Controls
