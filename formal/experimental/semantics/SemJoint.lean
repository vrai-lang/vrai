import SemCheck
import SemFixtures
import ScopeInventory

/-!
# Joint regression with the scope classifier (#531, #580)

The semantics and the classifier's inventory name the same occurrences and physical slots
on one source. The fixture repeats an invariant and an assumption, states two bounds that
share slot 0, faults in a constant binding and leaves the deadlock policy implicit. Only this
regression imports the inventory; the semantics itself imports only `ScopeIdentity`.
-/

namespace SourceSem.Joint
open Fixtures

/-- The classifier's inventory of the selected model. -/
def inventoryOf (g : Surface.Graph) (m : String) : Option Scope.Inventory :=
  match g.files with
  | [f] =>
    (f.ast.items.findSome? fun
      | .model x => if x.name.text = m then some x else none
      | _ => none).map (Scope.inventory 64 f.ast.items)
  | _ => none

def frameOf (g : Surface.Graph) (m : String) : Option Frame :=
  match readFrame g m with
  | .ok fr => some fr
  | _ => none

/-- Invariant occurrences: the same zero-based indices, duplicates kept. -/
def sameInvariants (g : Surface.Graph) (m : String) : Bool :=
  match inventoryOf g m, frameOf g m with
  | some inv, some fr =>
    fr.requests.map (fun (o, _) => (o.entry, o.index, o.key, (Scope.RequestOcc.span o).lo)) ==
      inv.invariants.map fun o => (o.entry, o.index, o.key, (Scope.RequestOcc.span o).lo)
  | _, _ => false

/-- Assumption occurrences: the same indices and names, repeats kept. -/
def sameAssumptions (g : Surface.Graph) (m : String) : Bool :=
  match inventoryOf g m, frameOf g m with
  | some inv, some fr =>
    fr.assumptions.map (fun (o, f) => (o.index, [f.name.text], (Scope.RequestOcc.span o).lo)) ==
      inv.assumptions.map fun r => (r.index, r.key, (Scope.RequestOcc.span r).lo)
  | _, _ => false

/-- Slots: the semantics' slots by shared identity equal the inventory's, with the same
physical numbers, and the semantics evaluates exactly that many at a state. -/
def sameSlots (g : Surface.Graph) (m : String) (v : Val) : Bool :=
  match inventoryOf g m, frameOf g m, observe g m v with
  | some inv, some fr, some (_, ps) =>
    let theirs := Scope.slots inv.generated inv.invariants
    match fr.slots, fr.bounded with
    | .ok mine, .ok b =>
      mine == theirs && b == !inv.generated.isEmpty &&
        mine.map (Scope.Slot.physical b) == theirs.map (Scope.Slot.physical !inv.generated.isEmpty) &&
        ps.length == theirs.length
    | _, _ => false
  | _, _, _ => false

/-- The deadlock policy agrees, including the implicit default. -/
def sameDeadlock (g : Surface.Graph) (m : String) : Bool :=
  match inventoryOf g m, frameOf g m with
  | some inv, some fr =>
    fr.deadlock.enabled == inv.deadlock.enabled &&
      (match fr.deadlock, inv.deadlock with
        | .absent, .absent => true
        | .explicit j b _, .explicit j' b' _ => j == j' && b == b'
        | _, _ => false)
  | _, _ => false

/-- A constant fault names a binding entry the inventory lists, with the expected name. -/
def faultBinding (g : Surface.Graph) (m : String) (name : String) : Bool :=
  match inventoryOf g m, (load g m).obs with
  | some inv, .stop (.binding k e) =>
    k == name && inv.bindings.any fun b => b.entry == e && b.name.text == k
  | _, _ => false

def start : Val :=
  .record "State" ["x", "y"]
    (.ofList [.int 0, .map false (.ofList [.atom "D" 0, .atom "D" 1]) (.ofList [.int 0, .int 0])])

def one : Val :=
  .record "State" ["x", "y"]
    (.ofList [.int 1, .map false (.ofList [.atom "D" 0, .atom "D" 1]) (.ofList [.int 0, .int 0])])

theorem two_generated_checks :
    (inventoryOf joint "joint").map (·.generated.length) = some 2 := by decide +kernel

theorem invariants_agree : sameInvariants joint "joint" = true := by decide +kernel
theorem assumptions_agree : sameAssumptions joint "joint" = true := by decide +kernel
theorem slots_agree : sameSlots joint "joint" start = true := by decide +kernel
theorem deadlock_agrees :
    sameDeadlock joint "joint" = true ∧
      (inventoryOf joint "joint").map (·.deadlock.enabled) = some true := by decide +kernel
theorem binding_agrees : faultBinding joint "joint_fault" "K" = true := by decide +kernel

/-- Both bounds share slot 0, the duplicate invariant takes slots 1 and 2, and the fault in
invariant occurrence 2 is reported at physical slot 1 + 2 = 3, ahead of the deadlock. -/
theorem physical_slot :
    observe joint "joint" one =
      some (.done [] false, [.verdict .holds, .verdict .holds, .verdict .holds, .verdict .faults]) ∧
    Violation joint "joint" [one, start] (.predicateFault 3) :=
  ⟨by decide +kernel, checkViolation_sound (by decide +kernel)⟩

#print axioms two_generated_checks
#print axioms invariants_agree
#print axioms assumptions_agree
#print axioms slots_agree
#print axioms deadlock_agrees
#print axioms binding_agrees
#print axioms physical_slot

end SourceSem.Joint
