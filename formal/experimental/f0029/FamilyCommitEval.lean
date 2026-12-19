import FamilyCommitObservations
import FamilyGuardOutcomes

namespace F0029.Induction.Run
open Machine Family.Decl TypedTLA Pipeline

set_option maxRecDepth 32768
set_option maxHeartbeats 450000
set_option Elab.async false

def sourceTail (n : Nat) := match checked.proof.next.emit n with
  | .oneOf _ _ a => a
  | a => a

theorem sourceShape (n : Nat) :
    checked.proof.next.emit n = .oneOf "rm" (Machine.atoms (List.range n)) (sourceTail n) := by
  kernel_rfl

def withDomain (d : Expr) : Action :=
  .any [.letAct prepVar (.var actorVar) prepAction.a,
        .letAct decideVar (.var actorVar) (.any [
          .req (.and (.eq deciding.e (prepared (Γ := decideEnv)).e) (.forallIn canVar d canBody.e))
            (.ret (saving decideSelf decideParam committed).e),
          .req (.and eligible.e (.forallIn noneVar d noneBody.e))
            (.ret (saving decideSelf decideParam aborted).e)])]

theorem actionShape (n : Nat) :
    (translatedAction n).a = .oneOf actorVar (Machine.atoms (List.range n))
      (withDomain (Machine.atoms (List.range n))) := by
  let outer := actorSet (Φ := .empty) (Γ := Model.selfTy stateShape) n
  let inner := actorSet (Φ := .empty) (Γ := decideEnv) n
  have shape : (translatedAction n).a = .oneOf actorVar outer.e (withDomain inner.e) := by
    kernel_rfl
  rw [shape,show outer.e = Machine.atoms (List.range n) from actor_elements _,
    show inner.e = Machine.atoms (List.range n) from actor_elements _]

def srcPrep := match sourceTail 0 with
  | .any [a,_] => a
  | a => a

def srcRead : Expr := .mapIdx (.var "self") (.var "rm")
def srcSave (e : Expr) : Action := .ret (.mapUpdate (.var "self") (.var "rm") e)
def srcDecision (d : Expr) : Action :=
  let p := (prepared (Γ := decideEnv)).e
  let c := (committed (Γ := decideEnv)).e
  let a := (aborted (Γ := decideEnv)).e
  let w := (working (Γ := decideEnv)).e
  .any [
    .req (.and (.eq srcRead p) (.forallIn "rm" d (.or (.eq srcRead p) (.eq srcRead c)))) (srcSave c),
    .req (.and (.mem srcRead (.setInsert w (.setInsert p .setEmpty)))
      (.forallIn "rm" d (.not (.eq srcRead c)))) (srcSave a)]

theorem sourceArms (n : Nat) :
    sourceTail n = .any [srcPrep,.letAct "#arg.rm" (.var "rm")
      (.letAct "rm" (.var "#arg.rm") (srcDecision (Machine.atoms (List.range n))))] := by
  kernel_rfl

theorem actorAgreement (n : Nat) (v w : Val) :
    evalActionM machineCfg ((Model.env v).extend actorVar w)
      (withDomain (Machine.atoms (List.range n))) =
    evalActionM machineCfg ((Model.env v).extend "rm" w) (sourceTail n) := by
  rw [sourceArms]
  unfold withDomain
  refine either_outcomes ?_ ?_
  · kernel_rfl
  rw [alias_outcome (v := w) (by kernel_rfl),alias_outcome (v := w) (by kernel_rfl),
    alias_outcome (v := w) (by kernel_rfl)]
  unfold srcDecision
  apply either_outcomes <;> apply all_guard_outcomes <;> try intro x
  all_goals kernel_rfl

theorem allOutcomes (n : Nat) (pos : 0 < n) (v : Val) :
    evalActionM Surface.elabCfg (Model.env v) (translatedAction n).a =
      (instanceAtSize n pos).source.successors v := by
  unfold Source.successors
  rw [instanceSize,actionShape]
  refine Eq.trans ?_ (checked.proof.next.preserves (ρ := Model.env v) (n := n))
  rw [sourceShape]
  exact choice_outcomes rfl (actorAgreement n v)

#print axioms actionShape
run_cmd audit ``actionShape
#print axioms actorAgreement
run_cmd audit ``actorAgreement
#print axioms allOutcomes
run_cmd audit ``allOutcomes
end F0029.Induction.Run
