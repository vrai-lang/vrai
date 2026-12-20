import InstanceRangeIntervals
import InstanceRangeTest
import InstanceRangeOutput

namespace F0029.Instance.Case
open _root_.Surface Family.Decl Pipeline.Surface Pipeline.Surface.Tr TypedTLA
set_option maxRecDepth 32768
set_option maxHeartbeats 4000000
set_option Elab.async false

def shape := Finite.Run.checked.source.plan.state.core
def fieldTest : Ranges.Pred :=
  let v := Ranges.member 0 3 false
  Ranges.checkFields (Ranges.checkMap 398 (Ranges.member 0 2 true) v) v (fun _ => Tm.var "self")

def generated : Tm .empty (Pipeline.Model.selfTy shape) .bool :=
  (fieldTest (Pipeline.Model.selfTy shape)).toOption.get (by kernel_rfl)

theorem testResult {l : Log} (keep : Keeps l) :
    typeOkOf (completed l) (.def_ ownerId) shape 0 = .ok (some generated) := by
  have ready : tyOk (Φ := .empty) (cx (completed l)) 0 400 (.def_ ownerId)
      (fun _ => Tm.var "self") = .ok (some fieldTest) := by
    apply Ranges.recordOk (d := 397) (fs := columns) (name := witness.owner)
      (rangeDomains keep).1 (rangeDomains keep).2
    all_goals kernel_rfl
  dsimp only [typeOkOf]
  unfold cx at ready
  rw [ready]
  have ok : fieldTest (Pipeline.Model.selfTy shape) = .ok generated := by kernel_rfl
  simp only [bind,Except.bind,ok]
  rfl

theorem generatedSlot :
    Finite.Run.quoted.invs.head? = some generated.e ∧
    Finite.Run.checked.source.plan.generated.isSome = true := by
  exact ⟨by kernel_rfl,by kernel_rfl⟩

theorem atStart :
    typeOkOf (completed (capture atEntry)) (.def_ ownerId) shape 0 = .ok (some generated) :=
  testResult keepsAtEntry

/-- The remaining checker hypotheses are local body runs, the call
graph and preservation of the earlier Int sites. -/
theorem prefixFromBodies {l : Log}
    (runs : Visits nominal ownerId atEntry methods (capture atEntry) l)
    (none : ∀ x, l.refs.getD x [] = []) (keep : Keeps l) :
    Front.run subject.1 subject.2 = .ok (completed l) ∧
    stateOf (completed l) = .ok (.def_ ownerId,shape) ∧
    typeOkOf (completed l) (.def_ ownerId) shape 0 = .ok (some generated) ∧
    Finite.Run.quoted.invs.head? = some generated.e := by
  refine ⟨?_,(layout l).1,testResult keep,generatedSlot.1⟩
  rw [Front.run,Check.checkModel,afterBodies runs none]
  rfl

def clobber (l : Log) :=
  {l with types := l.types.insert (Ranges.site keyType.target.upper) .bool}

theorem rejectClobber (l : Log) : ¬ Keeps (clobber l) := by
  intro keep
  have atUpper : atEntry.tyAt.get? (Ranges.site keyType.target.upper) = some .int := by
    rw [show atEntry.tyAt = declared.tyAt.insert (Ranges.site limit.pos) .int by kernel_rfl,
      Std.HashMap.get?_insert,occupied]
    split <;> rfl
  have bad := keep _ atUpper
  simp [clobber] at bad

#print axioms prefixFromBodies
#print axioms rejectClobber
run_cmd Induction.audit ``prefixFromBodies
run_cmd Induction.audit ``rejectClobber
#print axioms testResult
#print axioms generatedSlot
#print axioms atStart
run_cmd Induction.audit ``testResult
run_cmd Induction.audit ``generatedSlot
run_cmd Induction.audit ``atStart
end F0029.Instance.Case
