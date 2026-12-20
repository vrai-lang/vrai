import FamilyAgreement
import FamilyRecordedTr
import FamilyInitialOutcome

namespace F0029.Induction.Run
open Machine Family.Decl Pipeline TypedTLA

set_option maxRecDepth 32768
set_option maxHeartbeats 2000000
set_option Elab.async false

def sourceQuant := (emitPreds 0 checked.proof.invs)[checked.source.index 0]'(of_decide_eq_true (by kernel_rfl))
def sourceVar := match sourceQuant with
  | .forallIn x _ _ => x
  | _ => ""
def sourceTest := match sourceQuant with
  | .forallIn _ _ e => e
  | _ => sourceQuant

theorem predicateShape (n : Nat) :
    emitPreds n checked.proof.invs =
      generatedTm.toList.map (·.e) ++ [.forallIn sourceVar (Machine.atoms (List.range n)) sourceTest] := by kernel_rfl

theorem pointwise (v w : Val) :
    evalM machineCfg .empty ((Model.env v).extend goalVar w) innerTm.e =
      evalM machineCfg .empty ((Model.env v).extend sourceVar w) sourceTest := by kernel_rfl

theorem quantifiedAgreement (n : Nat) (v : Val) :
    evalM Surface.elabCfg .empty (Model.env v) (goalTm n).e =
      evalM machineCfg .empty (Model.env v)
        (.forallIn sourceVar (Machine.atoms (List.range n)) sourceTest) := by
  change evalM machineCfg .empty (Model.env v)
    (.forallIn goalVar (actorSet (Φ := .empty) (Γ := Model.selfTy stateShape) n).e innerTm.e) = _
  rw [show (actorSet (Φ := .empty) (Γ := Model.selfTy stateShape) n).e =
      Machine.atoms (List.range n) from actor_elements _]
  rw [evalM,evalM,funext (pointwise v)]

theorem observationsAgreement (n : Nat) (pos : 0 < n) (v : Val) :
    ((generatedTm.toList ++ [goalTm n]).map (·.e)).map (evalM Surface.elabCfg .empty (Model.env v)) =
      (instanceAtSize n pos).source.observations v := by
  unfold Source.observations
  rw [instanceSize]
  refine Eq.trans ?_ (emit_preserves (ρ := Model.env v) (n := n) checked.proof.invs)
  rw [predicateShape,List.map_append,List.map_append,List.map_append,List.map_singleton,List.map_singleton,quantifiedAgreement]
  rfl

#print axioms observationsAgreement
run_cmd audit ``observationsAgreement
end F0029.Induction.Run
