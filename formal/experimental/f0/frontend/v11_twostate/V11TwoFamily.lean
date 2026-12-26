import V11Behavior
import V11Two

/-!
# Temporal binders under a family of fair actions

An experiment beside `readTwo`. Use the same model, fairness instances and older properties
as `readB`. A question left unsupported by that reading can be a formula with binders or
a predicate of a step. The two expansions are independent: every instance of the fairness
applies to every conjunct of the property.

Leave views out here: even a refutation would need `BehaviorContext.Sees` on every reachable
state. Leave an empty family out too. Nothing here changes what an older statement says.
-/

namespace F0.V11
open Surface

/-- The temporal projection of `readB`, keeping the source queries beside it for `pairingFrom`. -/
def familyTemporal (r : RefineContext) (b : Behaviors) : TemporalContext :=
  ⟨r, b.model.expansion.fairness, b.answers.map (·.brief), b.answers.filterMap (·.judged)⟩

def readFamilyTwo (g : Graph) (m : String) : Except Refusal TwoContext :=
  match readR g m .finite with
  | .error e => .error e
  | .ok r => match behaviors g m with
    | .error e => .error e
    | .ok b =>
      if b.model.views = [] ∧ b.model.expansion.vacant = [] ∧
          b.model.expansion.instances.any (fun i => !i.values.isEmpty) = true then
        match pairingFrom g m b.answers with
        | .error e => .error e
        | .ok js => .ok ⟨familyTemporal r b, js⟩
      else .ok ⟨familyTemporal r b, []⟩

/-- No new reading of a fair action or an already selected property. Each judged formula
comes from a source query that the same behavior context left unsupported. -/
theorem readFamilyTwo_reads {g m c} (h : readFamilyTwo g m = .ok c) {j} (mem : j ∈ c.judged) :
    (∃ ctx, readB g m = .ok ctx ∧ ctx.temporal = c.temporal ∧ ctx.model.views = [] ∧
      ctx.model.expansion.vacant = []) ∧
    ∃ b, behaviors g m = .ok b ∧ ∃ a ∈ b.answers, a.unread = true ∧
      ∃ env defs state, judgedOfTwo env defs state a.query = .ok j := by
  unfold readFamilyTwo at h
  split at h <;> try contradiction
  rename_i r base
  split at h <;> try contradiction
  rename_i b all
  split at h
  · rename_i eligible
    split at h <;> try contradiction
    rename_i js paired
    cases h
    constructor
    · unfold readB
      rw [base, all]
      exact ⟨_, rfl, rfl, eligible.1, eligible.2.1⟩
    · exact ⟨b, all, pairingFrom_reads paired j mem⟩
  · cases h
    cases mem

/-- An individual question about the requested source, independent of a certificate. -/
def FamilyTwoHolds (g : Graph) (m : String) (k : Occurrence) : Prop :=
  ∃ c, readFamilyTwo g m = .ok c ∧ ∃ j ∈ c.judged, j.at_ = k ∧ c.Holds j

def FamilyTwoRefuted (g : Graph) (m : String) (k : Occurrence) (l : Loop V) : Prop :=
  ∃ c, readFamilyTwo g m = .ok c ∧ ∃ j ∈ c.judged, j.at_ = k ∧ c.Refutes j l.run

end F0.V11
