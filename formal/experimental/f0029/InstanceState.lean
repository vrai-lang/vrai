import InstanceAssemblyCase

/- The only remaining translator computations here are bodies. The
layout comes from the original checker tables, including their nominal ID. -/
namespace F0029.Instance.Run
open _root_.Surface Family.Decl Pipeline.Surface
set_option maxRecDepth 32768
set_option maxHeartbeats 4000000
set_option Elab.async false

def recordedState (l : Log) : Check.St := {afterChecks l with effects := []}

theorem fromLog : ∃ l, Front.run subject.1 subject.2 = .ok (recordedState l) := by
  obtain ⟨l,ok⟩ := completed
  refine ⟨l,?_⟩
  rw [Front.run,Check.checkModel,checker,Family.finish,ok.success]
  rfl

theorem readLayout (l : Log) :
    Tr.stateOf (recordedState l) = .ok (.def_ idx,checked.source.plan.state.core) := by
  unfold recordedState afterChecks declared
  rw [Methods.frame]
  kernel_rfl

theorem noGeneratedTest (l : Log) :
    Tr.typeOkOf (recordedState l) (.def_ idx) checked.source.plan.state.core 0 = .ok none ∧
    checked.source.plan.generated = none := by
  constructor
  · unfold recordedState afterChecks declared
    rw [Methods.frame]
    kernel_rfl
  · kernel_rfl

-- Preserve the nominal ID and every body write, changing only the kind
-- of the selected declaration. An abstract type has no record layout.
def hideRecord (s : Check.St) : Check.St :=
  {s with types := s.types.modify idx fun d => {d with kind := .abstract}}

theorem rejectAbstract : ∃ st, Front.run subject.1 subject.2 = .ok st ∧
    (hideRecord st).stateTy = some (.def_ idx) ∧
    (Tr.stateOf (hideRecord st)).toOption = none := by
  obtain ⟨l,front⟩ := fromLog
  refine ⟨_,front,?_⟩
  unfold recordedState afterChecks declared
  rw [Methods.frame]
  constructor <;> kernel_rfl

open Tr in
def BodyResults (st : Check.St) (h : Frame.Input) (a b : _root_.Surface.FnItem) (S : TypedTLA.Ty)
    (g : Option (Tm .empty (Pipeline.Model.selfTy S) .bool)) (t : TFull) : Prop :=
  ∃ i n vs,
    stepActOf st S (a,0,key h.init) (fun _ => none) false = .ok i ∧
    stepActOf st S (b,0,key h.next) (Pipeline.Model.selfTy S) true = .ok n ∧
    (h.invs.map Frame.Ref.expr).mapM (statePred st S) = .ok vs ∧
    t = Assembly.finish h ⟨S,i,n,g,vs⟩

open Tr in
theorem bodies_iff {S : TypedTLA.Ty} {st : Check.St} {h : Frame.Input} {a b : _root_.Surface.FnItem}
    {c : Front.CTy} {g} (layout : stateOf st = .ok (c,S)) (gen : typeOkOf st c S 0 = .ok g)
    (t : TFull) :
    (Assembly.bodies st h a b).map (Assembly.finish h) = .ok t ↔ BodyResults st h a b S g t := by
  simp only [BodyResults,Assembly.bodies,layout,bind,Except.bind,gen,pure,Except.pure,Except.map]
  cases stepActOf st S (a,0,key h.init) (fun _ => none) false <;>
    cases stepActOf st S (b,0,key h.next) (Pipeline.Model.selfTy S) true <;>
    cases (h.invs.map Frame.Ref.expr).mapM (statePred st S) <;>
    simp [eq_comm]

open Tr in
/-- The layout and the absence of a generated invariant agree without
assuming successful translation. Characterize every successful output. -/
theorem remaining : Finite.Certified checked Finite.Run.claim ∧
    checked.source.plan.generated = none ∧ ∃ st a b,
    Front.run subject.1 subject.2 = .ok st ∧
    behaviorOf st = .ok ⟨0,frame.init.owner.text,(a,0,key frame.init),(b,0,key frame.next)⟩ ∧
    stateOf st = .ok (.def_ idx,checked.source.plan.state.core) ∧
    typeOkOf st (.def_ idx) checked.source.plan.state.core 0 = .ok none ∧
    ∀ t, Tr.accept subject.1 subject.2 = .ok t ↔
      BodyResults st frame a b checked.source.plan.state.core none t := by
  obtain ⟨cert,st,a,b,_,front,actions,_,_,full,ok⟩ := assembly
  obtain ⟨l,log⟩ := fromLog
  have same := Except.ok.inj (front.symm.trans log)
  subst st
  obtain ⟨gen,absent⟩ := noGeneratedTest l
  refine ⟨cert,absent,_,a,b,front,actions,readLayout l,gen,?_⟩
  rw [ok,full]
  exact fun t => bodies_iff (readLayout l) gen t

#print axioms rejectAbstract
#print axioms remaining
run_cmd Induction.audit ``rejectAbstract
run_cmd Induction.audit ``remaining
end F0029.Instance.Run
