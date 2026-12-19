import FamilyTranslated
import FamilyOutcomes

namespace F0029.Induction.Run
open Family.Decl Machine TypedTLA Pipeline

set_option maxRecDepth 32768
set_option maxHeartbeats 2000000
set_option Elab.async false

-- Isolate the two different binding sequences from their common body.
def sourceChoice := checked.proof.next.emit 0
def sourceOuter := match sourceChoice with
  | .oneOf x _ _ => x
  | _ => ""
def sourceTail := match sourceChoice with
  | .oneOf _ _ a => a
  | _ => sourceChoice

theorem sourceShape (n : Nat) :
    checked.proof.next.emit n = .oneOf sourceOuter (Machine.atoms (List.range n)) sourceTail := by
  kernel_rfl

theorem actionShape (n : Nat) :
    (translatedAction n).a =
      .oneOf actorVar (Machine.atoms (List.range n)) translatedTail.a := by
  exact congrArg (fun d => Action.oneOf actorVar d translatedTail.a)
    (actor_elements (Φ := .empty) (Γ := Model.selfTy stateShape) (List.range n))

theorem actorAgreement (v w : Val) :
    evalActionM Surface.elabCfg ((Model.env v).extend actorVar w) translatedTail.a =
      evalActionM machineCfg ((Model.env v).extend sourceOuter w) sourceTail := by
  kernel_rfl

theorem allOutcomes (n : Nat) (pos : 0 < n) (v : Val) :
    evalActionM Surface.elabCfg (Model.env v) (translatedAction n).a =
      (instanceAtSize n pos).source.successors v := by
  unfold Source.successors
  rw [instanceSize,actionShape]
  refine Eq.trans ?_ (checked.proof.next.preserves (ρ := Model.env v) (n := n))
  rw [sourceShape]
  exact choice_outcomes rfl (actorAgreement v)

#print axioms allOutcomes
run_cmd audit ``allOutcomes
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
