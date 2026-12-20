import Surface.Syntax

/-!
# Source identities and observations (#531)

The vocabulary shared by the independent source semantics and the scope classifier (#580).
It imports only the surface syntax, so the classifier can name a source occurrence without
the evaluator. Identities are read from the original graph: a unit path and a span, plus the
key or zero-based position the source gives the occurrence. Nothing here comes from a
checker table, a resolver, evidence or a target term.
-/

deriving instance DecidableEq for Surface.Span

namespace SourceSem
open Surface

/-- A source occurrence: the graph unit (file path as exported) and its byte span. -/
structure Site where
  unit : String
  span : Span
  deriving DecidableEq, Repr

/-- The selection: the graph's entry unit and the model name. -/
structure Selection where
  entry : String
  model : String
  deriving DecidableEq, Repr

/-- A constant, by its declared name. `decl` is the top-level `const` item and `binding` the
model entry that gives its value, when the value is not written on the item. -/
structure ConstantId where
  key : String
  decl : Site
  binding : Option Site
  deriving DecidableEq, Repr

/-- An assumption occurrence: its zero-based position in the model's `assumptions` list and
the function it names. Repeated names are separate occurrences. -/
structure AssumptionId where
  index : Nat
  name : String
  site : Site
  deriving DecidableEq, Repr

/-- A requested invariant occurrence: zero-based position in `invariants`, and the two-part
path `owner::member`. Duplicates are kept as separate occurrences. -/
structure RequestId where
  index : Nat
  owner : String
  member : String
  site : Site
  deriving DecidableEq, Repr

/-- A predicate slot. The generated range check, when the state type declares any bound, is
one slot ahead of every request. -/
inductive Slot where
  | generated
  | request (index : Nat)
  deriving DecidableEq, Repr

/-- The physical position of a slot. `generated` is the number of generated slots (0 or 1). -/
def Slot.physical (generated : Nat) : Slot → Nat
  | .generated => 0
  | .request i => generated + i

/-- The deadlock policy and the entry that sets it; absence means the default, true. -/
structure Policy where
  deadlock : Bool
  site : Option Site
  deriving DecidableEq, Repr

/-- Why the semantics gives no observation. A gap is never a fault: it marks a construct
outside this slice, an ill-formed frame or name, or exhausted evaluation fuel. -/
inductive Gap where
  | fuel
  | construct (rule : String) (span : Span)
  | name (text : String)
  | frame (why : String)
  deriving DecidableEq, Repr

/-- The verdict of one predicate slot at one state. -/
inductive Pred where
  | holds
  | fails
  | fault
  | gap (g : Gap)
  deriving DecidableEq, Repr

/-- Why loading or initialization stopped. These are never refusals and get no receipt. -/
inductive LoadStop where
  | constantFault (key : String)
  | assumptionFault (index : Nat)
  | assumptionRejected (index : Nat)
  | initFault
  | emptyStart
  deriving DecidableEq, Repr

/-- The mandatory failure at a state, in diagnosis priority order: a step fault, then the
lowest faulting slot, then the lowest false slot, then an enabled deadlock. -/
inductive Failure where
  | stepFault
  | predicateFault (physical : Nat)
  | predicateFalse (physical : Nat)
  | deadlock
  deriving DecidableEq, Repr

end SourceSem
