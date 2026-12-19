import FamilyDomain

namespace F0029.Family.Decl
open TypedTLA Pipeline.Surface.Tr

theorem actor_elements {Φ Γ} (xs : List Nat) :
    (setLit (Φ := Φ) (Γ := Γ) .atom (xs.map Tm.atomLit)).e = Machine.atoms xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => exact congrArg (Expr.setInsert (.atomLit x)) ih

/-- The same domain and pointwise equal computations give identical ordered
outputs and fault flags. No quotient by successor membership or permutation. -/
theorem choice_outcomes {cfg : Cfg} {ρ : ValEnv} {d e : Expr} {x y : Var} {a b : Action}
    (domain : d = e)
    (same : ∀ v, evalActionM cfg (ρ.extend x v) a = evalActionM cfg (ρ.extend y v) b) :
    evalActionM cfg ρ (.oneOf x d a) = evalActionM cfg ρ (.oneOf y e b) := by
  subst e
  rw [evalActionM,evalActionM,funext same]

theorem alias_outcome {cfg : Cfg} {ρ : ValEnv} {x y : Var} {v : Val} {a : Action}
    (bound : ρ x = some v) :
    evalActionM cfg ρ (.letAct y (.var x) a) = evalActionM cfg (ρ.extend y v) a := by
  rw [evalActionM,evalM,bound]

run_cmd Induction.audit ``choice_outcomes
end F0029.Family.Decl
