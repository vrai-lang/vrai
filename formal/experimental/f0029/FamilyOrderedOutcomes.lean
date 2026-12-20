import FamilyGuardOutcomes

namespace F0029.Family.Decl
open _root_.Surface Pipeline.Surface Pipeline.Surface.Tr TypedTLA

set_option maxRecDepth 32768
set_option maxHeartbeats 550000
set_option Elab.async false

open Machine

variable {ρ σ : ValEnv} {cfg : Cfg}

theorem forall_rows {x y : Var} {a b : TypedTLA.Expr} {ns : List Nat}
    (body : ∀ w, evalM machineCfg .empty (ρ.extend x w) a =
      evalM machineCfg .empty (σ.extend y w) b) :
    evalM machineCfg .empty ρ (.forallIn x (Machine.atoms ns) a) =
    evalM machineCfg .empty σ (.forallIn y (Machine.atoms ns) b) := by
  rw [evalM,evalM,atoms_eval,atoms_eval,funext body]

/-- Production uses a flat list of alternatives. The source folds the same
list to the right. Exact concatenation preserves multiplicity and faults. -/
theorem split_outcomes {a b c : Action} {as : List Action}
    (head : evalActionM cfg ρ a = evalActionM cfg σ b)
    (tail : evalActionM cfg ρ (.any as) = evalActionM cfg σ c) :
    evalActionM cfg ρ (.any (a :: as)) = evalActionM cfg σ (.any [b,c]) := by
  rw [evalActionM] at tail
  rw [evalActionM,evalActionM]
  simp only [evalActionsM,head,tail,List.append_nil,Bool.or_false]

run_cmd Induction.audit ``forall_rows
run_cmd Induction.audit ``split_outcomes
end F0029.Family.Decl
