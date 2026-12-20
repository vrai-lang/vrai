import FamilyDomain

namespace F0029.Family.Decl
open TypedTLA Pipeline.Surface.Tr

theorem actor_elements {Φ Γ} (xs : List Nat) :
    (setLit (Φ := Φ) (Γ := Γ) .atom (xs.map Tm.atomLit)).e = Machine.atoms xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => exact congrArg (Expr.setInsert (.atomLit x)) ih

theorem alias_outcome {cfg : Cfg} {ρ : ValEnv} {x y : Var} {v : Val} {a : Action}
    (bound : ρ x = some v) :
    evalActionM cfg ρ (.letAct y (.var x) a) = evalActionM cfg (ρ.extend y v) a := by
  rw [evalActionM,evalM,bound]

run_cmd Induction.audit ``actor_elements
run_cmd Induction.audit ``alias_outcome
end F0029.Family.Decl
