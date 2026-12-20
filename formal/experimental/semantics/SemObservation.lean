import ScopeIdentity

/-!
# Semantic observations (#531)

The shared source vocabulary (zero-based positions, request occurrences, `Verdict`,
`LoadStop`) is the classifier's `ScopeIdentity` (#580). This module adds only what belongs
to the semantics: gaps, a slot verdict that may be a gap, and the diagnosed failure.
-/

deriving instance DecidableEq for Surface.Span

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

/-- One predicate slot at one state: a `Scope.Verdict`, or a gap. -/
inductive Pred where
  | verdict (v : Scope.Verdict)
  | gap (g : Gap)
  deriving DecidableEq

/-- The mandatory failure at a state, by physical slot, in diagnosis priority order: a step
fault, then the lowest faulting slot, then the lowest false slot, then an enabled deadlock.
Every `Scope.GeneratedOcc` shares slot 0, present when the state type states a bound;
invariant occurrence `i` is slot `i` plus the number of generated slots. -/
inductive Failure where
  | stepFault
  | predicateFault (slot : Nat)
  | predicateFalse (slot : Nat)
  | deadlock
  deriving DecidableEq

end SourceSem
