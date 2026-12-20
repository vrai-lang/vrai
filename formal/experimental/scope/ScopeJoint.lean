import ScopeControls
import SemSystem

/-!
# Joint identity regression with the independent semantics

Compiled against both implementations: the classifier's inventory and the semantics'
frame, slots and load (`formal/experimental/semantics`). Both read the same exported
source and name occurrences with the shared `Scope` identities. Each check compares the
occurrences or physical slots the two produce. These are elaborator checks over one
fixture with two models, and the variant payload fixture.
-/

namespace Scope.Joint
open Surface Scope Scope.Controls Scope.Fixtures

def frameOf (m : String) : Option SourceSem.Frame :=
  (graph joint).bind fun g => match SourceSem.readFrame g m with
    | .ok fr => some fr
    | _ => none

def invOf (m : String) : Option Inventory := (run lim (graph joint) m).bind Outcome.inv?

def frameIn (src m : String) : Option SourceSem.Frame :=
  (graph src).bind fun g => match SourceSem.readFrame g m with
    | .ok fr => some fr
    | _ => none

def invIn (src m : String) : Option Inventory := (run lim (graph src) m).bind Outcome.inv?

/-- An occurrence by identity: list, entry position, index, written path and span. -/
def occ (o : RequestOcc) : RequestList × Nat × Nat × List String × Nat × Nat :=
  (o.list, o.entry, o.index, o.key, o.span.lo, o.span.hi)

/-- The semantics' physical slots, from its own slot list and bound test. -/
def semSlots (fr : SourceSem.Frame) : Option (List Nat) :=
  match fr.slots, fr.bounded with
  | .ok ss, .ok b => some (ss.map (Slot.physical b))
  | _, _ => none

-- Both lanes place both models in scope or read their frames.
#guard (invOf "joint").isSome && (invOf "faulty").isSome
#guard (frameOf "joint").isSome && (frameOf "faulty").isSome

-- Duplicate invariants: the same occurrences, duplicates kept.
#guard ((invOf "joint").map fun i => i.invariants.map occ) ==
  ((frameOf "joint").map fun fr => fr.requests.map (occ ·.1))
#guard ((invOf "joint").map fun i => i.invariants.length) == some 3

-- Repeated assumptions: the same occurrences.
#guard ((invOf "joint").map fun i => i.assumptions.map occ) ==
  ((frameOf "joint").map fun fr => fr.assumptions.map (occ ·.1))
#guard ((invOf "joint").map fun i => i.assumptions.length) == some 2

-- Two generated bounds share slot 0, then invariant occurrences: the same slots.
#guard ((invOf "joint").map fun i => i.generated.length) == some 2
#guard (invOf "joint").map Inventory.slots == ((frameOf "joint").bind fun fr => match fr.slots with
  | .ok ss => some ss
  | _ => none)
#guard ((invOf "joint").map fun i => i.slots.map (Slot.physical i.bounded)) ==
  (frameOf "joint").bind semSlots
#guard ((invOf "joint").map fun i => i.slots.map (Slot.physical i.bounded)) == some [0, 1, 2, 3]

-- A variant payload bound is the only request: it lands in slot 0 on both sides, and both
-- count the selection as bounded.
#guard ((invIn payload "modes").map fun i => (i.generated.length, i.slots, i.bounded)) ==
  some (1, [.generated], true)
#guard (invIn payload "modes").map Inventory.slots == ((frameIn payload "modes").bind fun fr =>
  match fr.slots with
  | .ok ss => some ss
  | _ => none)
#guard ((invIn payload "modes").map fun i => i.slots.map (Slot.physical i.bounded)) ==
  (frameIn payload "modes").bind semSlots
#guard (frameIn payload "modes").bind semSlots == some [0]

-- The semantics evaluates exactly that many predicate slots at a start.
#guard match (graph joint).map (SourceSem.load · "joint"), invOf "joint" with
  | some (.ready ctx (v :: _)), some i => (SourceSem.preds ctx v).length == i.slots.length
  | _, _ => false

-- Constant faults: the semantics stops loading at the binding the inventory names.
#guard match (graph joint).map (fun g => (SourceSem.load g "faulty").obs), invOf "faulty" with
  | some (.stop (.binding k j)), some i => i.bindings.map (fun b => (b.name.text, b.entry)) == [(k, j)]
  | _, _ => false

-- Implicit deadlock policy: absent, so enabled, in both.
#guard match invOf "joint", frameOf "joint" with
  | some i, some fr =>
    (match i.deadlock, fr.deadlock with
     | .absent, .absent => true
     | _, _ => false) && i.deadlock.enabled && fr.deadlock.enabled
  | _, _ => false

-- Discriminating mutants: one slot per generated bound, or a dropped duplicate invariant,
-- no longer agrees with the semantics.
#guard ((invOf "joint").map fun i =>
  i.generated.map (fun _ => 0) ++ i.invariants.map (fun o => o.index + i.generated.length)) !=
  (frameOf "joint").bind semSlots
#guard ((invOf "joint").map fun i => (i.invariants.eraseIdx 2).map occ) !=
  ((frameOf "joint").map fun fr => fr.requests.map (occ ·.1))

end Scope.Joint
