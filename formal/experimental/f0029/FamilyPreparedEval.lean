import FamilyPreparedActors

namespace F0029.Induction.Run

set_option maxRecDepth 32768
set_option maxHeartbeats 1200000
set_option Elab.async false

open Machine Family.Decl TypedTLA Pipeline

def yesWith (d : Expr) : Action :=
  let cond := if waitsForVotes then Expr.and idle.e
      (.forallIn commitVar d (.mem (.var commitVar) (ballots commitSelf).e)) else idle.e
  .req cond (.ret (decide true commitMsg).e)

theorem actionShape (n : Nat) :
    let dom := Machine.atoms (List.range n)
    (translatedAction n).a = .any [yesWith dom,noAction.a,.oneOf actorVar dom managers] := by
  dsimp only
  rw [← actor_elements (Φ := .empty) (Γ := SelfEnv)]
  kernel_rfl

theorem yesAgreement (n : Nat) (v : Val) :
    evalActionM machineCfg (Model.env v) (yesWith (Machine.atoms (List.range n))) =
      evalActionM machineCfg (Model.env v) (srcCommit (Machine.atoms (List.range n))) := by
  first
  | refine all_guard_outcomes ?_ (fun w => ?_) ?_ <;> kernel_rfl
  | kernel_rfl

theorem allOutcomes (n : Nat) (pos : 0 < n) (v : Val) :
    evalActionM Surface.elabCfg (Model.env v) (translatedAction n).a =
      (instanceAtSize n pos).source.successors v := by
  unfold Source.successors
  rw [instanceSize,actionShape]
  refine Eq.trans ?_ (checked.proof.next.preserves (ρ := Model.env v) (n := n))
  rw [sourceShape]
  refine split_outcomes (yesAgreement n v) (either_outcomes ?_ ?_)
  · kernel_rfl
  · exact choice_outcomes rfl (managerAgreement v)

#print axioms actionShape
run_cmd audit ``actionShape
#print axioms yesAgreement
run_cmd audit ``yesAgreement
#print axioms allOutcomes
run_cmd audit ``allOutcomes
end F0029.Induction.Run
