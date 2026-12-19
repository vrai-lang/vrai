import FamilyOutcomes

namespace F0029.Family.Decl
open _root_.Surface Pipeline.Surface Pipeline.Surface.Tr TypedTLA

set_option maxRecDepth 32768
set_option maxHeartbeats 450000
set_option Elab.async false

variable {ρ σ : ValEnv} {cfg : Cfg} {a b c d : Action}

theorem either_outcomes
    (l : evalActionM cfg ρ a = evalActionM cfg σ c)
    (r : evalActionM cfg ρ b = evalActionM cfg σ d) :
    evalActionM cfg ρ (.any [a,b]) = evalActionM cfg σ (.any [c,d]) := by
  rw [evalActionM,evalActionM]
  simp only [evalActionsM,l,r]

theorem all_guard_outcomes {e f g h : TypedTLA.Expr} {x y : Var} {ns : List Nat}
    (test : evalM machineCfg .empty ρ e = evalM machineCfg .empty σ f)
    (row : ∀ w, evalM machineCfg .empty (ρ.extend x w) g =
      evalM machineCfg .empty (σ.extend y w) h)
    (thenDo : evalActionM machineCfg ρ a = evalActionM machineCfg σ b) :
    evalActionM machineCfg ρ (.req (.and e (.forallIn x (Machine.atoms ns) g)) a) =
      evalActionM machineCfg σ (.req (.and f (.forallIn y (Machine.atoms ns) h)) b) := by
  have all : evalM machineCfg .empty ρ (.forallIn x (Machine.atoms ns) g) =
      evalM machineCfg .empty σ (.forallIn y (Machine.atoms ns) h) := by
    rw [evalM,evalM,Machine.atoms_eval,Machine.atoms_eval,funext row]
  have guard : evalM machineCfg .empty ρ (.and e (.forallIn x (Machine.atoms ns) g)) =
      evalM machineCfg .empty σ (.and f (.forallIn y (Machine.atoms ns) h)) := by
    rw [evalM,evalM,test,all]
  rw [evalActionM,evalActionM,guard,thenDo]

run_cmd Induction.audit ``either_outcomes
run_cmd Induction.audit ``all_guard_outcomes
end F0029.Family.Decl
