import WithinRank
import V11Ranking

/-!
# Fair refinement from a ranked leads-to property

An experimental statement using the model fairness of V11Ranking. The declared
property must have a proved ranking under the model's only weakly fair action.
Use the raw enabledness of that action. The ranking itself must justify both
agreement with admitted enabledness and fair extension of every prefix.
-/

namespace F0.V11.RankedMap
open SourceSem

/-- Spec actions have answers, and the image of every fair model behavior is fair. -/
def Holds (s : Context) (r : Ranked) (f : FairRefined) : Prop :=
  (∀ v, s.Within v → ∃ a, f.refined.imageOf v = .ok a ∧ f.goals.fairness.Answers a) ∧
  ∀ σ, s.Behavior σ → r.FairRaw s σ → ∀ τ, f.refined.Follows σ τ → f.goals.fairness.Fair τ

/-- All requested starts and steps, the ranked property including machine closure,
and every clause of every requested spec. -/
def Claim (g : Surface.Graph) (m : String) (i : Nat) (requests : List Occurrence) : Prop :=
  ∃ c rs r, WithinRank.read g m = some c ∧ c.all.map (·.at_) = requests ∧
    rankedOf g m i = .ok (rs, r) ∧ c.whole.Safe ∧ r.Holds c.base.steps.context ∧
    ∀ f ∈ c.judged, Holds c.base.steps.context r f

/-- For a weak goal it suffices to show that whenever its action can change
the image, the model property is waiting for its conclusion. -/
def Bridge (r : Ranked) (f : FairRefined) (v : V) : Prop :=
  ∃ a, f.refined.imageOf v = .ok a ∧ ∀ k ∈ f.goals.fairness.clauses,
    k.strong = false ∧ ∃ ws, f.goals.fairness.changes k a = .ok ws ∧
      (ws = [] ∨ r.Waits v)

theorem holds {s : Context} {r : Ranked} {f : FairRefined} (ranked : r.Holds s)
    (link : ∀ v, s.Within v → Bridge r f v) : Holds s r f := by
  constructor
  · intro v inside
    obtain ⟨a, image, goals⟩ := link v inside
    refine ⟨a, image, fun k hk => ?_⟩
    obtain ⟨ws, answer, _⟩ := (goals k hk).2
    exact ⟨ws, answer⟩
  · intro σ b fair τ follows k hk
    have at_ := fun n => link _ (b.within n)
    have step : ∀ n, k.strong = false ∧ (f.goals.fairness.Disabled k (τ n) ∨ r.Waits (σ n)) := by
      intro n
      obtain ⟨a, image, goals⟩ := at_ n
      obtain ⟨weak, ws, answer, cases⟩ := goals k hk
      refine ⟨weak, cases.imp_left fun empty => ?_⟩
      rw [Fairness.Disabled, Res.ok.inj ((follows n).symm.trans image)]
      exact empty ▸ answer
    left
    rw [(step 0).1]
    intro n
    rcases (step n).2 with off | wait
    · exact ⟨n, Nat.le_refl n, off⟩
    obtain ⟨m, le, done⟩ := ranked.leads σ b ((ranked.agrees σ b).mpr fair) n wait.1
    refine ⟨m, le, (step m).2.resolve_right fun still => ?_⟩
    cases done.symm.trans still.2

end F0.V11.RankedMap
