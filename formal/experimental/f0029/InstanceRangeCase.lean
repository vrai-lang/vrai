import InstanceRangeCache
import InstanceConstantCase
import FiniteVerify

namespace F0029.Instance.Case
open _root_.Surface Fields Ranges Family.Decl
open Pipeline.Surface.Front (lay layDepth)
set_option maxRecDepth 32768
set_option maxHeartbeats 6000000
set_option Elab.async false

def rangeItems : List Item → Option (Ranges.Alias × Span × StructItem)
  | [.type ⟨x,[],.alias e,sp⟩,.struct r] => do return (⟨x,← Ranges.parse e⟩,sp,r)
  | _ => none

def bound := before subject.1 file model units book constants
def selected := (rangeItems (bound.units[0]!.file.items.filter declaration)).get (by kernel_rfl)
def keyType := selected.1
def record := selected.2.2
def ownerId := (book.index record.name.text).get (by kernel_rfl)
def columns := (keyType.layout record.fields).get (by kernel_rfl)
def populated := complete keyType record ownerId columns bound

theorem rangeDefinitions : Check.defineTypes.run bound = .ok ((),populated) := by
  have initialBounds : BoundReady bound := by
    refine ⟨by kernel_rfl,by kernel_rfl,by kernel_rfl,by kernel_rfl,?_⟩
    intro x
    left
    change (∅ : Std.HashMap (Nat × Nat × Nat) Check.Ty).get? x = none
    simp
  have owner : bound.names.get? record.name.text = some (.def_ ownerId) :=
    Names.Book.hit types.lookup (by kernel_rfl)
  have target : bound.names.get? keyType.name.text = some (.alias keyType.target.expr 0) := by
    change book.names.get? _ = _
    rw [types.lookup]
    kernel_rfl
  have valid : keyType.target.valid := by
    intro _
    kernel_rfl
  have legal : keyType.legal :=
    ⟨of_decide_eq_true (by kernel_rfl),of_decide_eq_true (by kernel_rfl),by kernel_rfl⟩
  exact Ranges.define (s := bound) (a := keyType) (r := record) (sp := selected.2.1)
    ⟨by kernel_rfl,by kernel_rfl,by kernel_rfl,by kernel_rfl,by kernel_rfl⟩
    (by kernel_rfl) initialBounds valid legal (by kernel_rfl) target
    (by change (∅ : Std.HashMap String Check.Ty).get? _ = none; simp)
    (by kernel_rfl) owner (by kernel_rfl) (by kernel_rfl)

theorem sameSelection : subject = (Finite.Run.graph,Finite.Run.selection) := by kernel_rfl

theorem rangePacket :
    subject = (Finite.Run.graph,Finite.Run.selection) ∧
    witness = Witness.ordinary Finite.Run.checked ∧
    Finite.Certified Finite.Run.checked Finite.Run.claim ∧
    inventory = observed ∧
    Check.checkModelInfo subject.1 subject.2 true false = Fields.finish populated ∧
    populated.types[ownerId]? = some ⟨witness.owner,.struct columns⟩ ∧
    populated.typeUnits[ownerId]? = some 0 ∧
    sourceNames file witness.owner = [columns.map Check.Field.name] ∧
    populated.aliasTys.get? keyType.name.text = some keyType.target.type ∧
    populated.boundExprs.get? (toString (keyType.target.hi - 1)) =
      some (boundLit keyType.target.hi keyType.target.upper,0,true) ∧
    lay populated layDepth (.def_ ownerId) = some Finite.Run.checked.source.plan.state.core :=
  ⟨sameSelection,by kernel_rfl,Finite.Run.verified.2,verified.2.2.1,
    bindings.checker.trans (Fields.continueAt rangeDefinitions),
    by kernel_rfl,by kernel_rfl,by kernel_rfl,aliasCached,
    originalEndpoint (by kernel_rfl) (of_decide_eq_true (by kernel_rfl)) (by kernel_rfl),
    by kernel_rfl⟩

#print axioms rangePacket
run_cmd Induction.audit ``rangePacket
end F0029.Instance.Case
