import TemporalStatementV11

/-!
# The v1.1 source statement for progress

Unsigned and experimental. A claim here says that **every** property of a model holds under the fairness that the model
sets. It has no meaning of its own: it is `TemporalStatementV11.Claim` with the outcome `holds` of all properties, and
it names the clauses of the fairness beside them.

- There is at least one property, and no property is left open (`claim_selected`). So `properties` is never an omission,
  and `fairness` is one only as long as a refinement is open (`properties_covered`, `fairness_covered`).
- The clauses are those of the source. A claim with others, or with none, is no claim about it (`claim_fixed`).
- The states, the starts and the steps are those of `TemporalStatementV11` too: the model is safe, its step properties
  hold, and a fair behavior goes on from every reachable state (`claim_safe`, `claim_holds`).

A model has such a claim whether its states were listed or not. How it was proved is not a part of the statement, and
nothing that checks a certificate is imported here.
-/

namespace ProgressStatementV11
open Surface F0.V11
open SourceDraft (Setting Scope)

/-- Every property of the model holds under its fairness, whose clauses are `fairness` in source order. -/
def Claim (g : Graph) (m : String) (scope : Scope) (constraints : List Setting) (steps : Option Listing)
    (requests : List (Occurrence × Standing)) (pending : List Request) (asked : List (Occurrence × AskedT))
    (fairness : List Clause) : Prop :=
  asked ≠ [] ∧
    TemporalStatementV11.Claim g m scope constraints steps requests pending asked (.holds (asked.map (·.1))) ∧
      ∃ f as, answers g m = .ok (f, as) ∧ f.clauses = fairness

theorem standing_unique {asked : List (Occurrence × AskedT)} (distinct : (asked.map (·.1)).Nodup) {a b}
    (ha : a ∈ asked) (hb : b ∈ asked) (same : a.1 = b.1) : a = b := by
  induction asked with
  | nil => cases ha
  | cons x xs ih =>
    rw [List.map_cons, List.nodup_cons] at distinct
    rcases List.mem_cons.mp ha with p | p <;> rcases List.mem_cons.mp hb with q | q
    · exact p.trans q.symm
    · exact (distinct.1 (List.mem_map.mpr ⟨_, q, by rw [← same, p]⟩)).elim
    · exact (distinct.1 (List.mem_map.mpr ⟨_, p, by rw [same, q]⟩)).elim
    · exact ih distinct.2 p q

/-! ## What a claim says -/

/-- **Projection.** It is a claim of the older statement, with the same scope and lists. -/
theorem claim_temporal {g m scope ks ps rs pending asked fs} (h : Claim g m scope ks ps rs pending asked fs) :
    TemporalStatementV11.Claim g m scope ks ps rs pending asked (.holds (asked.map (·.1))) := h.2.1

/-- The model is safe and its step properties hold, by the statement that knows no fairness. -/
theorem claim_safe {g m scope ks ps rs pending asked fs} (h : Claim g m scope ks ps rs pending asked fs) :
    ∃ scope', RefineStatementV11.Claim g m .finite scope' ks ps rs pending .safe :=
  let ⟨scope', below, _⟩ := TemporalStatementV11.claim_below h.2.1
  ⟨scope', below⟩

/-- **Every property is judged.** None is constrained, reduced, unsupported or under a fairness without a meaning. -/
theorem claim_selected {g m scope ks ps rs pending asked fs} (h : Claim g m scope ks ps rs pending asked fs) :
    ∀ a ∈ asked, ∃ parts, a.2 = .selected parts := by
  obtain ⟨plan, filters, d, _⟩ := h.2.1
  intro a ha
  obtain ⟨parts, mem⟩ := TemporalStatementV11.claim_holds h.2.1 a.1 (List.mem_map.mpr ⟨a, ha, rfl⟩)
  exact ⟨parts, by rw [standing_unique (TemporalStatementV11.claim_distinct d) ha mem rfl]⟩

/-- **The meaning.** What the reader gives for the source has these clauses, and each of its judged properties holds of
every fair behavior from every start. By `Holds.closed` there is one through every reachable state. -/
theorem claim_holds {g m scope ks ps rs pending asked fs} (h : Claim g m scope ks ps rs pending asked fs) :
    ∃ c, readT g m = .ok c ∧ c.fairness.clauses = fs ∧ c.refined.Safe ∧ c.judged.map (·.at_) = asked.map (·.1) ∧
      ∀ j ∈ c.judged, c.Holds j := by
  obtain ⟨_, claim, f, as, all, rfl⟩ := h
  have selected := claim_selected ⟨‹_›, claim, f, as, all, rfl⟩
  obtain ⟨plan, filters, d, c, bound, safe, holds⟩ := claim
  obtain ⟨_, as', all', standings, _⟩ := readT_parts bound.1
  cases all.symm.trans all'
  obtain ⟨_, as', all', rfl⟩ := d.properties
  cases all.symm.trans all'
  obtain ⟨_, _, _, picked, _⟩ := attachedT d.prepared bound.1
  refine ⟨c, bound.1, rfl, safe, ?_, fun j hj => ?_⟩
  · rw [picked, TemporalContext.selected, standings, List.filter_eq_self.mpr]
    intro a ha
    obtain ⟨p, e⟩ := selected a ha
    rw [e]
    rfl
  · have mem := TemporalStatementV11.judged_selected d bound.1 hj
    obtain ⟨i, hi, place, ok⟩ := holds j.at_ (List.mem_map.mpr ⟨_, mem, rfl⟩)
    cases judged_unique bound.1 hi hj place
    exact ok

theorem leaves_none {asked : List (Occurrence × AskedT)} :
    TemporalStatementV11.leaves (.holds (asked.map (·.1))) asked = [] := by
  refine List.eq_nil_iff_forall_not_mem.mpr fun k hk => ?_
  obtain ⟨⟨a, ha⟩, no⟩ := TemporalStatementV11.mem_leaves.mp hk
  have yes : k ∈ asked.map (·.1) := List.mem_map.mpr ⟨_, ha, rfl⟩
  simp [TemporalStatementV11.Outcome.decides] at no
  exact no a ha

/-- `properties` is not an omission. -/
theorem properties_covered {g m scope ks ps rs pending asked fs} (h : Claim g m scope ks ps rs pending asked fs) :
    ∀ a ∈ asked, ("properties", a.1.position) ∉ scope.omitted := by
  obtain ⟨_, _, d, _⟩ := h.2.1
  intro a ha om
  obtain ⟨k, hk, _⟩ := (TemporalStatementV11.properties_retained d ha).mp om
  simp [leaves_none] at hk

/-- `fairness` is none either, unless a refinement is open: a fair one is about the fairness as well. -/
theorem fairness_covered {g m scope ks ps rs asked fs} (h : Claim g m scope ks ps rs [] asked fs) :
    ∀ i, ("fairness", i) ∉ scope.omitted := by
  obtain ⟨some_, ⟨plan, _, d, _⟩, _⟩ := h
  intro i om
  have set : ("fairness", i) ∈ StepStatementV11.uncovered plan := by
    have := d.omissions ▸ om
    exact (List.mem_filter.mp (List.mem_filter.mp this).1).1
  rcases (TemporalStatementV11.fairness_retained d set).mp om with none_ | left_ | left_
  · exact some_ none_
  · exact left_ leaves_none
  · exact left_ rfl

/-! ## What the claims say of each other -/

/-- **Nothing can be swapped.** Every list, the scope and the clauses are functions of the source and the model. A
claim about this model that drops or changes one of them is false. -/
theorem claim_fixed {g m scope scope' ks ks' ps ps' rs rs' pending pending' asked asked' fs fs'}
    (a : Claim g m scope ks ps rs pending asked fs) (b : Claim g m scope' ks' ps' rs' pending' asked' fs') :
    scope = scope' ∧ ks = ks' ∧ ps = ps' ∧ rs = rs' ∧ pending = pending' ∧ asked = asked' ∧ fs = fs' := by
  obtain ⟨_, a, _, _, all, rfl⟩ := a
  obtain ⟨_, b, _, _, all', rfl⟩ := b
  cases all.symm.trans all'
  have same : asked = asked' := by
    obtain ⟨_, _, d, _⟩ := a
    obtain ⟨_, _, e, _⟩ := b
    obtain ⟨_, _, has, rfl⟩ := d.properties
    obtain ⟨_, _, has', rfl⟩ := e.properties
    cases has.symm.trans has'
    rfl
  subst same
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := TemporalStatementV11.claim_fixed a b
  exact ⟨h1, h2, h3, h4, h5, h6, rfl⟩

/-- **Never both.** No property of the model has a fair lasso that breaks it, in any claim. -/
theorem claim_exclusive {g m scope scope' ks ks' ps ps' rs rs' pending pending' asked asked' fs k l}
    (a : Claim g m scope ks ps rs pending asked fs) :
    ¬ TemporalStatementV11.Claim g m scope' ks' ps' rs' pending' asked' (.refuted k l) := by
  intro b
  obtain ⟨parts, mem⟩ := TemporalStatementV11.claim_refuted b
  refine TemporalStatementV11.claim_exclusive a.2.1 ?_ b
  obtain ⟨_, _, d, _⟩ := a.2.1
  obtain ⟨_, _, e, _⟩ := b
  obtain ⟨_, _, has, rfl⟩ := d.properties
  obtain ⟨_, _, has', rfl⟩ := e.properties
  cases has.symm.trans has'
  exact List.mem_map.mpr ⟨_, mem, rfl⟩

/-- **Full.** A claim that omits nothing leaves no refinement open. By `claim_selected` it leaves no property open
whatever its scope is. -/
theorem recover_full {g m ks ps rs pending asked fs} (h : Claim g m .Full ks ps rs pending asked fs) : pending = [] :=
  (TemporalStatementV11.recover_full h.2.1).2

/-! ## Claims from proofs -/

/-- The refinements that a claim leaves open. -/
def pendingOf (g : Graph) (m : String) (asked : List (Occurrence × AskedT)) : List Request :=
  TemporalStatementV11.pendingOf g m (.holds (asked.map (·.1)))

/-- What the source must be asked before a proof is a claim. The kernel evaluates it. -/
def describes (g : Graph) (m : String) (scope : Scope) (constraints : List Setting) (steps : Option Listing)
    (requests : List (Occurrence × Standing)) (asked : List (Occurrence × AskedT)) (fairness : List Clause)
    (coverage : F0.Canonical.Coverage) : Bool :=
  !asked.isEmpty &&
    TemporalStatementV11.describes g m scope constraints steps requests asked coverage (.holds (asked.map (·.1))) &&
      match answers g m with
      | .ok (f, _) => decide (f.clauses = fairness)
      | .error _ => false

theorem claim {g m scope constraints steps requests asked fairness coverage}
    (d : describes g m scope constraints steps requests asked fairness coverage = true)
    (v : SafeT g m coverage (asked.map (·.1))) :
    Claim g m scope constraints steps requests (pendingOf g m asked) asked fairness := by
  simp only [describes, Bool.and_eq_true, Bool.not_eq_true'] at d
  obtain ⟨⟨some_, d⟩, l⟩ := d
  refine ⟨fun e => by simp [e] at some_, TemporalStatementV11.claim d v, ?_⟩
  split at l
  · rename_i f as all
    exact ⟨f, as, all, of_decide_eq_true l⟩
  · cases l

end ProgressStatementV11
