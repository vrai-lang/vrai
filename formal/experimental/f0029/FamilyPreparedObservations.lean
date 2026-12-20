import FamilyPreparedQuant
import FamilyPreparedDecision
import FamilyOrderedOutcomes

namespace F0029.Induction.Run

set_option maxRecDepth 32768
set_option maxHeartbeats 1200000
set_option Elab.async false

open Machine Family.Decl TypedTLA Pipeline

def goalTerms (n : Nat) := [goalTm n,preparedTm n,decisionTm,votesTm n]

def emitted (i : Nat) := (emitPreds 0 checked.proof.invs)[i]?.getD (.boolLit false)
def underAll : Expr → Expr
  | .forallIn _ _ e => e
  | e => e

theorem predicateShape (n : Nat) :
    let d := Machine.atoms (List.range n)
    emitPreds n checked.proof.invs =
      [.forallIn "rm1" d (.forallIn "rm2" d (underAll (underAll (emitted 0)))),
       .forallIn "rm" d (underAll (emitted 1)),emitted 2,
       .forallIn "rm" d (underAll (emitted 3))] := by
  dsimp only
  kernel_rfl

theorem targetShape (n : Nat) :
    let d := Machine.atoms (List.range n)
    (goalTerms n).map (·.e) =
      [.forallIn leftVar d (.forallIn rightVar d consistentTm.e),
       .forallIn preparedVar d preparedRow.e,decisionTm.e,
       .forallIn votesVar d votesRow.e] := by
  let a := actorSet (Φ := .empty) (Γ := SelfEnv) n
  let b := actorSet (Φ := .empty) (Γ := SelfEnv.extend leftVar .atom) n
  have shape : (goalTerms n).map (·.e) =
      [.forallIn leftVar a.e (.forallIn rightVar b.e consistentTm.e),
       .forallIn preparedVar a.e preparedRow.e,decisionTm.e,
       .forallIn votesVar a.e votesRow.e] := rfl
  rw [shape,show a.e = Machine.atoms (List.range n) from actor_elements _,
    show b.e = Machine.atoms (List.range n) from actor_elements _]

theorem observationsAgreement (n : Nat) (pos : 0 < n) (v : Val) :
    ((goalTerms n).map (·.e)).map (evalM Surface.elabCfg .empty (Model.env v)) =
      (instanceAtSize n pos).source.observations v := by
  unfold Source.observations
  rw [instanceSize]
  refine Eq.trans ?_ (emit_preserves (ρ := Model.env v) (n := n) checked.proof.invs)
  rw [predicateShape,targetShape]
  change List.map (evalM machineCfg .empty (Model.env v)) _ = _
  simp only [List.map_cons,List.map_nil,List.cons.injEq]
  refine ⟨forall_rows (fun a => forall_rows (fun b => ?_)),forall_rows (fun a => ?_),
    ?_,forall_rows (fun a => ?_),trivial⟩
  all_goals kernel_rfl

#print axioms predicateShape
run_cmd audit ``predicateShape
#print axioms targetShape
run_cmd audit ``targetShape
#print axioms observationsAgreement
run_cmd audit ``observationsAgreement
end F0029.Induction.Run
