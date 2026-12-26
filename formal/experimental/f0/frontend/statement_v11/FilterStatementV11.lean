import V11Ranking
import V11Temporal

/-!
# Experimental symbolic responses under state constraints

The original temporal reader leaves constrained queries open. Reuse its property and
fairness compilers, with the admitted behaviors of V11Ranking. A fair step is a raw
change of the action. It must also be an admitted edge to occur in a behavior.
-/

namespace F0.V11.Progress.Filter
open Surface SourceSem Frontend Loading
open F0.Canonical (Coverage)

/-- Every occurrence, in source order. Keep the constraints on the loaded context. -/
def read (g : Graph) (m : String) : Option (Fairness × List JudgedT) := do
  let (plan, ks) ← (prepare g m).toOption
  guard (!ks.isEmpty)
  let .none ← (leftOut plan "symmetry").toOption | none
  let qs ← (queries plan).toOption
  guard (!qs.isEmpty)
  let fair ← (leftOut plan "fairness").toOption
  let .ok (env, defs, owner) := scene plan m | none
  let state ← declAt env owner
  let f ← (fairnessOf env defs state fair).toOption
  let js ← qs.mapM fun q => (judgedOfT env defs state q).toOption
  return (f, js)

def Continues (c : Context) (f : Fairness) (v : V) : Prop :=
  ∃ σ : Nat → V, σ 0 = v ∧ (∀ n, σ (n+1) = σ n ∨ c.Goes (σ n) (σ (n+1))) ∧ f.Fair σ

/-- Unsigned. The scope still records every omission of the underlying safety proof.
The additional conclusion is about exactly the source properties and fairness read above. -/
def Claim (g : Graph) (m : String) (scope : Coverage) : Prop :=
  ∃ c f js, BoundC g m scope c ∧ c.Safe ∧ read g m = some (f, js) ∧
    (∃ v ∈ c.base.starts, c.lets none v = .ok true) ∧
    (∀ v, c.Within v → Continues c f v ∧
      (∀ l ∈ f.clauses, ∃ ws, f.changes l v = .ok ws) ∧
      (∀ j ∈ js, ∀ i ∈ j.form.atoms, ∃ b, j.truth i v = .ok b)) ∧
    ∀ σ, c.Behavior σ → f.Fair σ → ∀ j ∈ js, j.Sat σ

end F0.V11.Progress.Filter

/-- The experimental response statement keeps the scope of the underlying safety proof. -/
abbrev FilterStatementV11.Claim := F0.V11.Progress.Filter.Claim
