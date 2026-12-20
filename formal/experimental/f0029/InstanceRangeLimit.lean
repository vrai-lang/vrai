import InstanceRangeCalls
import InstanceRangeSites
import InstanceValueCase
import InstanceConstantLoop
import InstanceSweeps

/- Run the selected literal through both production loops after the method
table is complete. Earlier range writes already occupy the type ledger. -/
namespace F0029.Instance.Case
open _root_.Surface
set_option maxRecDepth 32768
set_option maxHeartbeats 6000000
set_option Elab.async false

def limit := literals.head evaluated.1
def atEntry := Literal.recorded (Literal.typed declared limit.key) limit.pos

theorem written (p : Span) : declared.tyAt.get? (Ranges.site p) =
    (if record.fields.any (keyType.touches p) || keyType.target.touches p then
      some .int else none) := by
  rw [show declared.tyAt = populated.tyAt by kernel_rfl]
  exact Ranges.siteAt (a := keyType) (r := record) (i := ownerId) (fs := columns)
    (s := bound) p (by kernel_rfl)

theorem occupied : declared.tyAt.get? (Ranges.site keyType.target.upper) = some .int := by
  rw [written]
  kernel_rfl

theorem limitValue : Literal.Agrees witness declared limit := by
  have member := List.head_mem evaluated.1
  have before := evaluated.2 limit member
  have fresh : Literal.Fresh declared limit.key limit.pos := by
    refine ⟨by kernel_rfl,by kernel_rfl,by kernel_rfl,by kernel_rfl,by kernel_rfl,?_,
      by kernel_rfl,by kernel_rfl,by kernel_rfl,by kernel_rfl,?_,?_,?_,?_⟩
    · rw [show declared.constTys = {} by kernel_rfl]
      simp
    · change declared.tyAt.get? (Ranges.site limit.pos) = none
      rw [written]
      kernel_rfl
    · rw [show declared.wantAt = {} by kernel_rfl]
      simp
    · rw [show declared.monoTy = {} by kernel_rfl]
      simp
    · rw [show declared.monoWant = {} by kernel_rfl]
      simp
  refine Literal.agreeAt member fresh ?_ before.source
  rw [show declared.consts = inputState.consts by kernel_rfl]
  exact before.lookup

theorem entry :
    Check.defineConsts.run declared = .ok ([],atEntry) ∧
    Check.checkModelInfo subject.1 subject.2 true false = Calls.atBodies atEntry ∧
    atEntry.aliasTys.get? keyType.name.text = some keyType.target.type ∧
    atEntry.boundExprs.get? (toString (keyType.target.hi - 1)) =
      some (Family.Decl.boundLit keyType.target.hi keyType.target.upper,0,true) ∧
    atEntry.tyAt.get? (0,limit.pos.lo,limit.pos.hi) = some .int ∧
    atEntry.wantAt.get? (0,limit.pos.lo,limit.pos.hi) = none := by
  have ok := Literal.singleton limitValue (by kernel_rfl) (by kernel_rfl)
  refine ⟨ok,requested.1.trans (Schedule.continueAt ok),requested.2.2.2,?_,?_,?_⟩
  · rw [show atEntry.boundExprs = populated.boundExprs by kernel_rfl]
    exact Ranges.originalEndpoint (i := ownerId) (fs := columns) (by kernel_rfl)
      (of_decide_eq_true (by kernel_rfl)) (by kernel_rfl)
  · simp only [atEntry,Literal.recorded,show (Literal.typed declared limit.key).cur = 0 by kernel_rfl,
      Std.HashMap.get?_insert,beq_self_eq_true,↓reduceIte]
  · rw [show atEntry.wantAt = {} by kernel_rfl]
    simp

#eval (limit.key,limit.n)
#print axioms occupied
run_cmd Induction.audit ``occupied
#print axioms limitValue
run_cmd Induction.audit ``limitValue
#print axioms entry
run_cmd Induction.audit ``entry
end F0029.Instance.Case
