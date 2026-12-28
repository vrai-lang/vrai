import V11Confined

/-!
# Fair refinement within the constraints, experimental and unsigned

Keep raw starts and steps for safety. Only the behaviors are restricted. Enabledness
of both the model and spec is still tested on the raw actions. No property claim.
-/

namespace F0.V11.WithinRank
open Surface SourceSem Frontend Loading

/-- Compile the requests and fairness clauses before any model starts are
needed. This alone says nothing about whether the model loads or is safe. -/
def readRows (g : Graph) (m : String) :
    Option (Expansion × List (Occurrence × Owed) × List Refined × List FairRefined) := do
  let xs ← (placed g m .finite).toOption
  let (plan, fs) ← (prepare g m).toOption
  guard (!fs.isEmpty && (← (leftOut plan "symmetry").toOption).isNone)
  let .ok (env, defs, owner) := scene plan m | none
  let state ← declAt env owner
  let x ← (expansionOf env defs state (← (leftOut plan "fairness").toOption)).toOption
  guard x.vacant.isEmpty
  let rs := xs.map (rowWith (judgedRow env defs owner))
  let all := rs.filterMap (·.runs)
  let judged := rs.filterMap (·.fair)
  guard (all.map (·.at_) == xs.map (·.1.request.at_) && !judged.isEmpty &&
    judged.all fun f => !f.goals.instances.isEmpty)
  return (x, rs.map (·.brief), all, judged)

/-- Read every requested map and every fairness clause. Refuse if even one is unsupported. -/
def read (g : Graph) (m : String) : Option FairContext := do
  let c ← (readR g m .finite).toOption
  let (x, standings, all, judged) ← readRows g m
  return ⟨c, x, standings, all, judged⟩

def confined (c : FairContext) : ConfinedContext := ⟨c.base, ⟨c.model, []⟩, [], []⟩


def Holds (c : FairContext) (f : FairRefined) : Prop :=
  (∀ v, c.base.steps.context.Within v →
    ∃ a, f.refined.imageOf v = .ok a ∧ f.goals.fairness.Answers a) ∧
  ∀ σ, c.base.steps.context.Behaves σ → c.model.fairness.Fair σ →
    ∀ τ, f.refined.Follows σ τ → f.goals.fairness.Fair τ

/-- Every map in order. Safety includes raw exits and a start inside the constraints.
Every reachable admitted state must have an admitted fair continuation. -/
def Claim (g : Graph) (m : String) (requests : List Occurrence) : Prop :=
  ∃ c, read g m = some c ∧ c.all.map (·.at_) = requests ∧ c.whole.Safe ∧
    (∀ v, c.base.steps.context.Within v → c.model.fairness.Answers v ∧ (confined c).Continues v) ∧
    ∀ f ∈ c.judged, Holds c f

end F0.V11.WithinRank
