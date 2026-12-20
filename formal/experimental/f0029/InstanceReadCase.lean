import InstanceSelection
import FiniteFiles

/- One export, one exact selector, no finite search and no statement
about checker passes after selection. A missing witness fails the build. -/
namespace F0029.Instance.Case
open _root_.Surface
set_option maxRecDepth 32768
set_option maxHeartbeats 64000000
set_option Elab.async false

elab "readSubject%" : term => do
  let (_,g,n) ← Finite.input
  return Lean.toExpr (g,n)

def subject : Graph × String := readSubject%
def file := subject.1.files.head (of_decide_eq_true (by kernel_rfl))
def model := (Frame.named file.ast.items subject.2).head (of_decide_eq_true (by kernel_rfl))
def units := (Check.mkUnits file.ast subject.1).toOption.get (by kernel_rfl)

def inspect (g : Graph) (name : String) : Option (Witness g name) :=
  if (Frame.selectFiltered g name).isSome then
    (Machine.produceConstrained g name).map Witness.constrained
  else
    (Machine.produce g name).map Witness.ordinary

def witness : Witness subject.1 subject.2 := (inspect subject.1 subject.2).get (by decide +kernel)

theorem selection : Agreement witness file model units := by
  apply agree _ (by kernel_rfl) (by kernel_rfl)
  exact ⟨of_decide_eq_true (by kernel_rfl),by kernel_rfl,by kernel_rfl,by kernel_rfl,
    of_decide_eq_true (by kernel_rfl),by kernel_rfl,by kernel_rfl⟩

/- Occurrences come from the CLI claims. Assumption names are reconstructed
from the graph, with mandatory status checked separately in Python. -/
abbrev Inventory := List (String × String) × List String × Bool × Bool

elab "readInventory%" : term => do
  let j ← Lean.ofExcept (Lean.Json.parse (← IO.FS.readFile "inventory.json"))
  let keys ← Lean.ofExcept (j.getObjValAs? (List (String × String)) "invariants")
  let names ← Lean.ofExcept (j.getObjValAs? (List String) "assumptions")
  let constraints ← Lean.ofExcept (j.getObjValAs? Bool "constraints")
  let policy ← Lean.ofExcept (j.getObjValAs? Bool "deadlock")
  return Lean.toExpr (keys,names,constraints,policy)

def observed : Inventory := readInventory%
def inventory : Inventory :=
  (witness.header.invs.map Frame.Ref.key, witness.header.assumptions.refs.map (·.id.text),
    !(refs witness.filters).isEmpty, witness.header.deadlock)

theorem verified : subject.1.models.contains subject.2 = true ∧
    Agreement witness file model units ∧ inventory = observed ∧
    Family.matchesKeys subject.1 subject.2 observed.1 = true := by
  have inventory_eq : inventory = observed := by kernel_rfl
  exact ⟨by kernel_rfl,selection,inventory_eq,
    (selection.keys _).mpr (congrArg Prod.fst inventory_eq)⟩

#print axioms verified
run_cmd Induction.audit ``verified
end F0029.Instance.Case
