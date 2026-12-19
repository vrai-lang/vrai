import FamilyCommitGoal
import FamilyOutcomes

namespace F0029.Induction.Run
open Machine Family.Decl TypedTLA Pipeline

set_option maxRecDepth 32768
set_option maxHeartbeats 450000
set_option Elab.async false

def workingVal := Val.inl (.bool false)

theorem initialAgreement (n : Nat) (pos : 0 < n) :
    evalActionM Surface.elabCfg (fun _ => none) (initialAction n).a =
      (instanceAtSize n pos).source.initial := by
  have shape : (initialAction n).a =
      .ret (.mapOf startVar (Machine.atoms (List.range n)) (.inl (.boolLit false))) := by
    rw [← actor_elements (Φ := .empty) (Γ := fun _ => none)]
    rfl
  rw [shape]
  unfold Source.initial
  rw [instanceSize]
  refine Eq.trans ?_ (show Parametric.tabulate n workingVal = _ by kernel_rfl)
  change evalActionM machineCfg _ _ = _
  simp only [evalActionM,evalM,atoms_eval,rows_eq]
  rfl

theorem initialOutcomes (n : Nat) (pos : 0 < n) :
    evalActionM Surface.elabCfg (fun _ => none) (initialAction n).a =
      ([.map (Parametric.initialMap n workingVal)],false) := by
  rw [initialAgreement n pos,← Parametric.tabulate_eq]
  unfold Source.initial
  rw [instanceSize]
  kernel_rfl

def sourceTest := match (emitPreds 0 checked.proof.invs).head? with
  | some (.forallIn _ _ (.forallIn _ _ e)) => e
  | _ => .boolLit false

theorem predicateShape (n : Nat) :
    emitPreds n checked.proof.invs = [.forallIn "rm1" (Machine.atoms (List.range n))
      (.forallIn "rm2" (Machine.atoms (List.range n)) sourceTest)] := by kernel_rfl

theorem observationsAgreement (n : Nat) (pos : 0 < n) (v : Val) :
    [evalM Surface.elabCfg .empty (Model.env v) (goalTm n).e] =
      (instanceAtSize n pos).source.observations v := by
  unfold Source.observations
  rw [instanceSize]
  refine Eq.trans ?_ (emit_preserves (ρ := Model.env v) (n := n) checked.proof.invs)
  rw [predicateShape]
  let d := actorSet (Φ := .empty) (Γ := Model.selfTy stateShape) n
  let e := actorSet (Φ := .empty) (Γ := (Model.selfTy stateShape).extend leftVar .atom) n
  have shape : (goalTm n).e =
      .forallIn leftVar d.e (.forallIn rightVar e.e consistentTm.e) := rfl
  rw [shape]
  rw [show d.e = Machine.atoms (List.range n) from actor_elements _,
    show e.e = Machine.atoms (List.range n) from actor_elements _]
  have row (a b : Val) :
      evalM machineCfg .empty (((Model.env v).extend leftVar a).extend rightVar b) consistentTm.e =
      evalM machineCfg .empty (((Model.env v).extend "rm1" a).extend "rm2" b) sourceTest := by
    kernel_rfl
  have inner (a : Val) :
      evalM machineCfg .empty ((Model.env v).extend leftVar a)
        (.forallIn rightVar (Machine.atoms (List.range n)) consistentTm.e) =
      evalM machineCfg .empty ((Model.env v).extend "rm1" a)
        (.forallIn "rm2" (Machine.atoms (List.range n)) sourceTest) := by
    rw [evalM,evalM,funext (row a),atoms_eval,atoms_eval]
  refine congrArg (fun r => [r]) ?_
  change evalM machineCfg _ _ _ = _
  rw [evalM,evalM,funext inner]

#print axioms initialAgreement
run_cmd audit ``initialAgreement
#print axioms initialOutcomes
run_cmd audit ``initialOutcomes
#print axioms observationsAgreement
run_cmd audit ``observationsAgreement
end F0029.Induction.Run
