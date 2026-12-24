import SymStart
import SourceStatementV11

/-!
# A load whose starts were not evaluated

`loaded` in the ledger of `v11/` is a theorem about `readC`, so the kernel runs `init` and counts the
starts. `StartsNotEvaluated` says less, and costs no run of `init`: the source is admitted, everything the
loader reads apart from the starts is as stated, and the loader makes of any run of `init` what `finishC` does.

It does not say that `init` gives a state, that it runs without a fault or a gap, or how many starts there
are. So it does not even say that `readC` succeeds, and it is no `Outcome` of a `Claim`. `controls.py` has a
model without any start, one whose `init` faults and one that fails at once, and all three satisfy it.
-/

namespace StartFreeV11
open Surface F0.V11 F0.V11.Loads SourceStatementV11
open F0.Loading (Pending)
open SourceDraft (Setting Scope)

/-- The scope, the constraints and the open requests are bound to the source as in a `Claim`. The context lists
no start. `AroundC` is about every run of `init`, and none is evaluated. -/
def StartsNotEvaluated (g : Graph) (m : String) (scope : Scope) (constraints : List Setting)
    (pending : List Pending) : Prop :=
  ∃ plan filters, Describes g m scope constraints pending plan filters ∧
    ∃ c i, c.base.starts = [] ∧ c.base.scope = coverageOf plan ∧ AroundC g m c i

theorem describes_sound {g m scope constraints coverage}
    (d : describes g m scope constraints coverage = true) :
    ∃ plan fs, Describes g m scope constraints (pendingOf g m) plan fs ∧ coverageOf plan = coverage := by
  unfold describes at d
  split at d
  · cases d
  rename_i plan fs p
  simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true, Bool.not_eq_true',
    List.isEmpty_iff] at d
  obtain ⟨⟨⟨om, ks⟩, cov⟩, all⟩ := d
  have open_ : pendingOf g m = plan.pending := by simp only [pendingOf, p]
  refine ⟨plan, fs, ⟨p, prepare_source p, om, open_, ks, ?_⟩, cov⟩
  rintro rfl
  obtain ⟨ex, pe⟩ : plan.view.metadata.excluded = [] ∧ plan.pending = [] := by
    rcases all with h | h
    · cases h
    · exact h
  exact ⟨by simp only [coverageOf, ex, pe, List.map_nil], open_.trans pe, plan_view p ex⟩

theorem startsNotEvaluated {g m scope constraints coverage i} {c : Context}
    (d : describes g m scope constraints coverage = true) (none : c.base.starts = [])
    (same : c.base.scope = coverage) (around : AroundC g m c i) :
    StartsNotEvaluated g m scope constraints (pendingOf g m) := by
  obtain ⟨plan, fs, told, cov⟩ := describes_sound d
  exact ⟨plan, fs, told, c, i, none, same.trans cov.symm, around⟩

/-- What is missing for a load: a run of `init` that goes through and gives a state. -/
theorem StartsNotEvaluated.bound {g m scope ks pending} (h : StartsNotEvaluated g m scope ks pending) :
    ∃ plan fs c i, Describes g m scope ks pending plan fs ∧ ∀ raw, initial c.base.prog i = .done raw false →
      raw ≠ [] → BoundC g m (coverageOf plan) (startAt c raw) := by
  obtain ⟨plan, fs, d, c, i, _, same, around⟩ := h
  exact ⟨plan, fs, c, i, d, fun _ ran some => boundC around ran some same⟩

end StartFreeV11
