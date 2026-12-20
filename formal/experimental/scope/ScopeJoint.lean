import ScopeControls
import SemSystem

/-!
# Joint identity regression with the independent semantics

Compiled against both implementations: the classifier's inventory and the semantics'
frame, load and predicate slots (`formal/experimental/semantics`). Both read the same
exported source. Each check compares the occurrences or physical slots the two name.
These are elaborator checks over one fixture with two models.
-/

namespace Scope.Joint
open Surface Scope Scope.Controls Scope.Fixtures

def frameOf (m : String) : Option SourceSem.Frame :=
  (graph joint).bind fun g => match SourceSem.readFrame g m with
    | .ok fr => some fr
    | _ => none

def invOf (m : String) : Option Inventory := (run lim (graph joint) m).bind Outcome.inv?

def member (o : RequestOcc) : String := o.key.getLast?.getD ""

/-- The semantics' physical slots, by its own `Slot.physical`: one generated slot when a
field states a bound, then one slot per invariant occurrence. -/
def semSlots (fr : SourceSem.Frame) : List Nat :=
  let g := if fr.state.fields.any (fun d => (SourceSem.bounded 8 d.ty (.int 0)).isSome) then 1 else 0
  ((if g = 1 then [SourceSem.Slot.generated] else []) ++
    fr.requests.map (fun (p : SourceSem.RequestId × FnItem) => SourceSem.Slot.request p.1.index)).map (SourceSem.Slot.physical g)

-- Both lanes place both models in scope or read their frames.
#guard (invOf "joint").isSome && (invOf "faulty").isSome
#guard (frameOf "joint").isSome && (frameOf "faulty").isSome

-- Duplicate invariants: the same occurrences, by index and member, duplicates kept.
#guard ((invOf "joint").map fun i => i.invariants.map fun o => (o.index, o.key, o.span.lo, o.span.hi)) ==
  ((frameOf "joint").map fun fr => fr.requests.map fun (r, _) =>
    (r.index, [r.owner, r.member], r.site.span.lo, r.site.span.hi))
#guard ((invOf "joint").map fun i => i.invariants.length) == some 3

-- Repeated assumptions: the same occurrences, by index and function name.
#guard ((invOf "joint").map fun i => i.assumptions.map fun o => (o.index, member o, o.span.lo, o.span.hi)) ==
  ((frameOf "joint").map fun fr => fr.assumptions.map fun (a, _) =>
    (a.index, a.name, a.site.span.lo, a.site.span.hi))
#guard ((invOf "joint").map fun i => i.assumptions.length) == some 2

-- Two generated bounds share slot 0, then invariant occurrences: the same physical slots.
#guard ((invOf "joint").map fun i => i.generated.length) == some 2
#guard ((invOf "joint").map fun i => i.slots.map (Slot.physical i.bounded)) ==
  (frameOf "joint").map semSlots
#guard ((invOf "joint").map fun i => i.slots.map (Slot.physical i.bounded)) == some [0, 1, 2, 3]

-- The semantics evaluates exactly that many predicate slots at a start.
#guard match (graph joint).map (SourceSem.load · "joint"), invOf "joint" with
  | some (.ready ctx (v :: _)), some i => (SourceSem.preds ctx v).length == i.slots.length
  | _, _ => false

-- Constant faults: the semantics stops loading at the binding the inventory names.
#guard match (graph joint).map (fun g => (SourceSem.load g "faulty").obs), invOf "faulty" with
  | some (.stop (.constantFault k)), some i => i.bindings.map (·.name.text) == [k] && k == "LIMIT"
  | _, _ => false

-- Implicit deadlock policy: absent, so enabled, in both.
#guard match invOf "joint", frameOf "joint" with
  | some i, some fr => (match i.deadlock with | .absent => true | _ => false) && i.deadlock.enabled &&
    fr.policy.deadlock && fr.policy.site.isNone
  | _, _ => false

-- Discriminating mutants: one slot per generated bound, or a dropped duplicate invariant,
-- no longer agrees with the semantics.
#guard ((invOf "joint").map fun i =>
  i.generated.map (fun _ => 0) ++ i.invariants.map (fun o => o.index + i.generated.length)) !=
  (frameOf "joint").map semSlots
#guard ((invOf "joint").map fun i => (i.invariants.eraseIdx 2).map fun o => (o.index, o.key)) !=
  ((frameOf "joint").map fun fr => fr.requests.map fun (r, _) => (r.index, [r.owner, r.member]))

end Scope.Joint
