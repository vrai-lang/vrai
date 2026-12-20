import FamilyFrontend
import FamilyTemplate

/-!
Use the same evaluation proof for every family. Size two supplies candidate templates.
Both shapes must reconstruct the actual terms for arbitrary n before the checked
comparison can be used. The predicate comparison includes generated checks.
-/

namespace F0029.Induction.Run
open Machine Family.Decl Family.Template TypedTLA Pipeline Pipeline.Lowering

set_option maxRecDepth 32768
set_option maxHeartbeats 2000000
set_option Elab.async false

/-- The actor domain at size `n`, and the variable that stands for it in a template. -/
def domainAt (n : Nat) := Machine.atoms (List.range n)
def domainVar : Var := "#domain"

def stepSource := abstrA domainVar (domainAt 2) (checked.proof.next.emit 2)
def stepTarget := abstrA domainVar (domainAt 2) (translatedAction 2).a

theorem stepSourceShape (n : Nat) :
    checked.proof.next.emit n = substA domainVar (domainAt n) stepSource := by kernel_rfl
theorem stepTargetShape (n : Nat) :
    (translatedAction n).a = substA domainVar (domainAt n) stepTarget := by domain_shape
theorem stepCheck : checkAction machineCfg ["self",domainVar] stepSource stepTarget = true := by
  decide +kernel

theorem allOutcomes (n : Nat) (pos : 0 < n) (v : Val) :
    evalActionM Surface.elabCfg (Model.env v) (translatedAction n).a =
      (instanceAtSize n pos).source.successors v := by
  unfold Source.successors
  rw [instanceSize]
  refine Eq.trans ?_ (checked.proof.next.preserves (ρ := Model.env v) (n := n))
  rw [stepTargetShape,stepSourceShape]
  exact outcomes (fun _ _ => atoms_eval _) stepCheck (defined_self v _ _)

#print axioms allOutcomes
run_cmd audit ``allOutcomes

def initSource := abstrA domainVar (domainAt 2) (checked.proof.init.emit 2)
def initTarget := abstrA domainVar (domainAt 2) (initialAction 2).a

theorem initSourceShape (n : Nat) :
    checked.proof.init.emit n = substA domainVar (domainAt n) initSource := by kernel_rfl
theorem initTargetShape (n : Nat) :
    (initialAction n).a = substA domainVar (domainAt n) initTarget := by domain_shape
theorem initCheck : checkAction machineCfg [domainVar] initSource initTarget = true := by
  decide +kernel

theorem initialAgreement (n : Nat) (pos : 0 < n) :
    evalActionM Surface.elabCfg (fun _ => none) (initialAction n).a =
      (instanceAtSize n pos).source.initial := by
  unfold Source.initial
  rw [instanceSize]
  refine Eq.trans ?_ (checked.proof.init.preserves (ρ := fun _ => none) (n := n))
  rw [initTargetShape,initSourceShape]
  exact outcomes (fun _ _ => atoms_eval _) initCheck (defined_closed _ _)

#print axioms initialAgreement
run_cmd audit ``initialAgreement

def goalSource := (emitPreds 2 checked.proof.invs).map (abstr domainVar (domainAt 2))
def goalTarget := (familyModel 2).invs.map (abstr domainVar (domainAt 2))

theorem goalSourceShape (n : Nat) :
    emitPreds n checked.proof.invs = goalSource.map (subst domainVar (domainAt n)) := by
  kernel_rfl
theorem goalTargetShape (n : Nat) :
    (familyModel n).invs = goalTarget.map (subst domainVar (domainAt n)) := by domain_shape
theorem goalCheck : checkPreds machineCfg ["self",domainVar] goalSource goalTarget = true := by
  decide +kernel

theorem observationsAgreement (n : Nat) (pos : 0 < n) (v : Val) :
    (familyModel n).invs.map (evalM Surface.elabCfg .empty (Model.env v)) =
      (instanceAtSize n pos).source.observations v := by
  unfold Source.observations
  rw [instanceSize]
  refine Eq.trans ?_ (emit_preserves (ρ := Model.env v) (n := n) checked.proof.invs)
  rw [goalSourceShape,goalTargetShape]
  exact readings (fun _ _ => atoms_eval _) goalCheck (defined_self v _ _)

#print axioms observationsAgreement
run_cmd audit ``observationsAgreement

/-- No translation or checker premise. Existentials link the outputs of each
production reader to the input of the next and to the evaluated action. -/
theorem productionAgreement (n : Nat) (pos : 0 < n) :
    ∃ info s c S b, ∃ a : Surface.Tr.Ta .empty (Model.selfTy S) S,
      _root_.Surface.Check.checkModelInfo (graphAt n) request.2 true false = .ok (info,s) ∧
      Surface.Tr.stateOf s = .ok (c,S) ∧ Surface.Tr.behaviorOf s = .ok b ∧
      Surface.Tr.stepActOf s S b.next (Model.selfTy S) true = .ok a ∧
      ∀ v, evalActionM Surface.elabCfg (Model.env v) a.a =
        (instanceAtSize n pos).source.successors v := by
  obtain ⟨last,run,step⟩ := translated n pos
  exact ⟨_,_,_,stateShape,route,translatedAction n,run.1,run.2.2,run.2.1,step,allOutcomes n pos⟩

#print axioms productionAgreement
run_cmd audit ``productionAgreement

theorem anchorAgreement :
    ∃ info s c S b, ∃ a : Surface.Tr.Ta .empty (Model.selfTy S) S,
      _root_.Surface.Check.checkModelInfo request.1 request.2 true false = .ok (info,s) ∧
      Surface.Tr.stateOf s = .ok (c,S) ∧ Surface.Tr.behaviorOf s = .ok b ∧
      Surface.Tr.stepActOf s S b.next (Model.selfTy S) true = .ok a ∧
      ∀ v, evalActionM Surface.elabCfg (Model.env v) a.a = checked.source.successors v := by
  have pos : 0 < header.labels.length := of_decide_eq_true (by kernel_rfl)
  obtain ⟨info,s,c,S,b,a,run,state,behavior,step,agrees⟩ := productionAgreement _ pos
  rw [original] at run
  refine ⟨info,s,c,S,b,a,run,state,behavior,step,?_⟩
  intro v
  refine (agrees v).trans ?_
  unfold Machine.Source.successors
  rw [instanceSize]
  kernel_rfl

#print axioms anchorAgreement
run_cmd audit ``anchorAgreement

end F0029.Induction.Run
