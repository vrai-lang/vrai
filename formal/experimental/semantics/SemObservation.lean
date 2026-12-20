import ScopeIdentity

/-!
# Semantic observations (#531)

The source identities (zero-based positions, request occurrences, slots and the deadlock
policy) are the classifier's `ScopeIdentity` (#580). Observations belong to the semantics:
gaps, predicate verdicts, load stops and diagnosed failures. A load stop names its
occurrence with those identities: a binding by name and entry position, an assumption by
its index in the list.
-/

namespace SourceSem
open Surface

/-- Why the semantics gives no observation: a construct outside this slice, an ill-formed
frame or name, or exhausted evaluation fuel. A gap is never a fault. -/
inductive Gap where
  | fuel
  | construct (rule : String) (span : Span)
  | name (text : String)
  | frame (why : String)
  deriving DecidableEq

/-- What a predicate slot evaluates to at one state. -/
inductive Verdict where
  | holds
  | fails
  | faults
  deriving DecidableEq

/-- One predicate slot at one state: a verdict, or a gap. -/
inductive Pred where
  | verdict (v : Verdict)
  | gap (g : Gap)
  deriving DecidableEq

/-- Why loading or initialization stopped. These are never refusals and get no receipt. -/
inductive LoadStop where
  | binding (name : String) (entry : Nat)
  /-- A range bound that faults when evaluated at load, by the span of its range type. -/
  | boundFault (span : Span)
  | assumptionFalse (index : Nat)
  | assumptionFault (index : Nat)
  | initFault
  | emptyStart
  deriving DecidableEq

/-- The mandatory failure at a state, by physical slot, in diagnosis priority order: a step
fault, then the lowest faulting slot, then the lowest false slot, then an enabled deadlock.
Slots are numbered by `Scope.Slot.physical`: every `Scope.GeneratedOcc` shares slot 0,
present when the state type states a bound, then one slot per invariant occurrence. -/
inductive Failure where
  | stepFault
  | predicateFault (slot : Nat)
  | predicateFalse (slot : Nat)
  | deadlock
  deriving DecidableEq

end SourceSem
