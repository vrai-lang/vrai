import Pipeline.WitnessCore
import Pipeline.WitnessInput

namespace Pipeline.Witness

open TypedTLA

def requested := "State::no_lost_update"

def replay (r : Report) : Bool :=
  match load with
  | .error _ => false
  | .ok b => r.name == requested && b.key == r.name &&
      b.model.M.invs[0]? == some b.pred && replayNamedInvC b.model.M (traceOf b r) 0

/-- Attribution starts at the decoded report. 'load' fixes the graph, instance,
sole resolved declaration and its independently translated predicate. -/
theorem replay_sound {r : Report} (h : replay r = true) :
    ∃ b, load = .ok b ∧ r.name = requested ∧ b.key = r.name ∧
      b.model.M.invs[0]? = some b.pred ∧
      clean b.model.M (traceOf b r) = true ∧ IsTraceC b.model.M (traceOf b r) ∧
      (∃ s, (traceOf b r).head? = some s ∧
        b.model.M.ev (Model.env s) b.pred = .ok (.bool false)) ∧ ¬ SafeC b.model.M := by
  unfold replay at h
  split at h
  · cases h
  · next b hb =>
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨⟨hn, hk⟩, hp⟩, hr⟩ := h
    obtain ⟨hc, ht, ⟨s, φ, hs, hi, he⟩, hu⟩ := replayNamedInvC_sound hr
    rw [hp] at hi
    cases hi
    exact ⟨b, hb, hn, hk, hp, hc, ht, ⟨s, hs, he⟩, hu⟩

end Pipeline.Witness
