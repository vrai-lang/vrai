import StepStatementV11
import V11Ranking

/-!
# The v1.1 source statement with one ranking

Unsigned and experimental. A claim here says that a model is safe, as in `SourceStatementV11`, and that one entry of
its `rankings` proves the property which the entry names: `LiveK`, with every obligation of the ranking, the
property itself and the machine closure of the fairness that it assumes.

A claim names the place of its ranking in the list. It covers a setting only as far as that one ranking does:

- `fairness`, because it is what the property assumes, and machine closure is a part of the outcome;
- `properties`, if the property of the ranking is the only one listed;
- `rankings`, if there is no other entry.

Everything else that the state semantics omits, the claim omits. So a ranking for the fairness of a refined spec
stays open, as does the refinement itself, whatever is proved here of another entry (`accounted`).
-/

namespace RankingStatementV11
open Surface F0.V11
open F0.Loading (Plan Pending)
open SourceDraft (Setting Scope omitted)
open SourceStatementV11 (slots)
open StepStatementV11 (Reads settingOf mem_omitted omitted_nil scopeOf scopeOf_omitted older prepare_reads)

/-- The settings that a proof of this ranking covers. -/
def covered (rs : Rankings) (s : RankSource) : List Setting :=
  ("fairness", rs.fairness) ::
    ((if rs.listed = [s.property] then [("properties", rs.properties)] else []) ++
      if rs.entries.length = 1 then [("rankings", rs.position)] else [])

/-- What the outcome does not cover. -/
def uncovered (p : Plan) (rs : Rankings) (s : RankSource) : List Setting :=
  (omitted p).filter (!(covered rs s).contains ·)

/-- How a claim must describe the model that the source gives, and its ranking. -/
structure Describes (g : Graph) (m : String) (scope : Scope) (constraints : List Setting) (settings : Rankings)
    (ranking : RankSource) (pending : List Pending) (plan : Plan) (filters : List Filter) : Prop where
  prepared : prepare g m = .ok (plan, filters)
  source : plan.source = g
  read : rankingsOf plan m = .ok settings
  chosen : rankSource plan m settings ranking.index = .ok ranking
  omissions : scope.omitted = uncovered plan settings ranking
  requests : pending = plan.pending
  slots : constraints = slots filters
  reads : Reads m plan filters

/-- The coverage is that of the state semantics, which still has every setting. `Describes.omissions` says what the
claim omits. -/
def Claim (g : Graph) (m : String) (scope : Scope) (constraints : List Setting) (settings : Rankings)
    (ranking : RankSource) (pending : List Pending) : Prop :=
  ∃ plan filters, Describes g m scope constraints settings ranking pending plan filters ∧
    LiveK g m ranking.index (coverageOf plan)

/-! ## What a claim leaves out -/

theorem leftOut_at {p : Plan} {key e i} (h : leftOutK p key = .ok (some (e, i))) : (key, i) ∈ omitted p := by
  unfold leftOutK at h
  split at h
  · cases h
  · rename_i k e' a j one
    cases h
    obtain ⟨m, name⟩ := List.mem_filter.mp (show (ModelEntry.set k e a, i) ∈ _ from one ▸ List.mem_singleton.mpr rfl)
    have name : k.text = key := by simpa [sets] using name
    exact mem_omitted.mpr (.inl ⟨_, m, by simp only [settingOf, name]⟩)
  · cases h

/-- The positions are those of the settings in the model. -/
theorem settings_at {p : Plan} {m rs} (h : rankingsOf p m = .ok rs) : ("fairness", rs.fairness) ∈ omitted p ∧
    ("properties", rs.properties) ∈ omitted p ∧ ("rankings", rs.position) ∈ omitted p := by
  unfold rankingsOf at h
  simp only [Bind.bind, Except.bind, Pure.pure, Except.pure] at h
  repeat' first
    | contradiction
    | (cases h; exact ⟨leftOut_at (by assumption), leftOut_at (by assumption), leftOut_at (by assumption)⟩)
    | split at h

theorem covered_mem {rs : Rankings} {s x} : x ∈ covered rs s ↔ x = ("fairness", rs.fairness) ∨
    (rs.listed = [s.property] ∧ x = ("properties", rs.properties)) ∨
      (rs.entries.length = 1 ∧ x = ("rankings", rs.position)) := by
  unfold covered
  split <;> split <;> simp_all

/-- **Nothing vanishes.** What the state semantics omits, a claim omits as well, or it is the fairness, the one
property or the one ranking of the model. -/
theorem accounted {g m scope ks rs s pending plan fs} (d : Describes g m scope ks rs s pending plan fs)
    (x : Setting) : x ∈ omitted plan ↔ x ∈ scope.omitted ∨ x ∈ covered rs s := by
  have named := settings_at d.read
  have covers : x ∈ covered rs s → x ∈ omitted plan := by
    rw [covered_mem]
    rintro (rfl | ⟨_, rfl⟩ | ⟨_, rfl⟩)
    · exact named.1
    · exact named.2.1
    · exact named.2.2
  rw [d.omissions, uncovered, List.mem_filter]
  by_cases h : x ∈ covered rs s <;> simp [h, covers]

/-- A second ranking keeps the setting open. -/
theorem others_open {g m scope ks rs s pending} (h : Claim g m scope ks rs s pending) (more : rs.entries.length ≠ 1) :
    ("rankings", rs.position) ∈ scope.omitted := by
  obtain ⟨plan, fs, d, _⟩ := h
  refine ((accounted d _).mp (settings_at d.read).2.2).resolve_right fun k => ?_
  rcases covered_mem.mp k with k | ⟨_, k⟩ | ⟨one, _⟩
  · simp at k
  · simp at k
  · exact more one

/-- So does a second property. -/
theorem properties_open {g m scope ks rs s pending} (h : Claim g m scope ks rs s pending)
    (more : rs.listed ≠ [s.property]) : ("properties", rs.properties) ∈ scope.omitted := by
  obtain ⟨plan, fs, d, _⟩ := h
  refine ((accounted d _).mp (settings_at d.read).2.1).resolve_right fun k => ?_
  rcases covered_mem.mp k with k | ⟨one, _⟩ | ⟨_, k⟩
  · simp at k
  · exact more one
  · simp at k

/-- **A ranking clears no refinement.** Each request that the source leaves open is among the omissions. -/
theorem requests_open {g m scope ks rs s pending} (h : Claim g m scope ks rs s pending) :
    ∀ r ∈ pending, ("refines", r.position) ∈ scope.omitted := by
  obtain ⟨plan, fs, d, _⟩ := h
  intro r mem
  refine ((accounted d _).mp (mem_omitted.mpr (.inr ⟨r, d.requests ▸ mem, rfl⟩))).resolve_right fun k => ?_
  rcases covered_mem.mp k with k | ⟨_, k⟩ | ⟨_, k⟩ <;> simp at k

/-! ## What the claims say of each other -/

/-- Everything but the place of the ranking is a function of the source. -/
theorem claim_fixed {g m scope scope' ks ks' rs rs' s s' pending pending'} (a : Claim g m scope ks rs s pending)
    (b : Claim g m scope' ks' rs' s' pending') : ks = ks' ∧ rs = rs' ∧ pending = pending' ∧
      (s.index = s'.index → s = s' ∧ scope = scope') := by
  obtain ⟨p, fs, d, _⟩ := a
  obtain ⟨q, gs, e, _⟩ := b
  cases d.prepared.symm.trans e.prepared
  cases Except.ok.inj (d.read.symm.trans e.read)
  refine ⟨d.slots.trans e.slots.symm, rfl, d.requests.trans e.requests.symm, fun k => ?_⟩
  cases Except.ok.inj (d.chosen.symm.trans (k ▸ e.chosen))
  refine ⟨rfl, ?_⟩
  have same := d.omissions.trans e.omissions.symm
  cases scope <;> cases scope' <;> simp_all [Scope.omitted]

/-- The outcome is about the one program and the one ranking that the source gives, and the ranking runs the methods
that the claim names. By `attachedK` they are compiled as the model's own are. -/
theorem claim_ranking {g m scope ks rs s pending} (h : Claim g m scope ks rs s pending) :
    ∃ c r, readC g m = .ok c ∧ rankedOf g m s.index = .ok (rs, r) ∧ r.source = s ∧ c.Safe ∧ r.Holds c := by
  obtain ⟨plan, fs, d, c, rs', r, bound, read, safe, holds⟩ := h
  obtain ⟨settings, source, _⟩ := attachedK d.prepared bound.1 read
  cases Except.ok.inj (settings.symm.trans d.read)
  exact ⟨c, r, bound.1, read, Except.ok.inj (source.symm.trans d.chosen), safe, holds⟩

/-- A claim is also a safe claim of the older statement, which lists all three settings as omissions. So nothing that
was proved before is lost or changed. -/
theorem claim_states {g m scope ks rs s pending} (h : Claim g m scope ks rs s pending) :
    ∃ scope', SourceStatementV11.Claim g m scope' ks pending .safe ∧
      ∀ x, x ∈ scope'.omitted ↔ x ∈ scope.omitted ∨ x ∈ covered rs s := by
  obtain ⟨plan, fs, d, live⟩ := h
  refine ⟨scopeOf (omitted plan), ⟨plan, fs, ?_, safeC_of_liveK live⟩, fun x => ?_⟩
  · rw [d.slots, d.requests]
    exact older d.prepared (scopeOf_omitted _)
  · rw [scopeOf_omitted]
    exact accounted d x

/-- A claim that omits nothing leaves no request open, and the state semantics leaves out no more than the fairness,
the one property and the one ranking of the model. -/
theorem recover_full {g m ks rs s pending} (h : Claim g m .Full ks rs s pending) :
    pending = [] ∧ rs.listed = [s.property] ∧ rs.entries.length = 1 ∧
      ∃ plan fs, Describes g m .Full ks rs s pending plan fs ∧
        ∀ e ∈ plan.view.metadata.excluded, settingOf e ∈ covered rs s := by
  have none : ∀ x : Setting, x ∉ Scope.Full.omitted := by simp [Scope.omitted]
  refine ⟨List.eq_nil_iff_forall_not_mem.mpr fun r m => none _ (requests_open h r m),
    Classical.byContradiction fun k => none _ (properties_open h k),
    Classical.byContradiction fun k => none _ (others_open h k), ?_⟩
  obtain ⟨plan, fs, d, _⟩ := h
  exact ⟨plan, fs, d, fun e m =>
    ((accounted d _).mp (mem_omitted.mpr (.inl ⟨e, m, rfl⟩))).resolve_left (none _)⟩

/-! ## Claims from proofs -/

/-- What the source must be asked before a proof is a claim. The kernel evaluates it. -/
def describes (g : Graph) (m : String) (scope : Scope) (constraints : List Setting) (settings : Rankings)
    (ranking : RankSource) (coverage : F0.Canonical.Coverage) : Bool :=
  match prepare g m with
  | .error _ => false
  | .ok (plan, fs) => decide (scope.omitted = uncovered plan settings ranking) && decide (constraints = slots fs) &&
      decide (coverageOf plan = coverage) &&
      match rankingsOf plan m with
      | .error _ => false
      | .ok rs => decide (rs = settings) && match rankSource plan m rs ranking.index with
        | .error _ => false
        | .ok s => decide (s = ranking)

theorem claim {g m scope constraints settings ranking coverage}
    (d : describes g m scope constraints settings ranking coverage = true) (v : LiveK g m ranking.index coverage) :
    Claim g m scope constraints settings ranking (SourceStatementV11.pendingOf g m) := by
  unfold describes at d
  split at d
  · cases d
  rename_i plan fs p
  simp only [Bool.and_eq_true, decide_eq_true_eq] at d
  obtain ⟨⟨⟨om, ks⟩, cov⟩, l⟩ := d
  split at l
  · cases l
  rename_i rs read
  simp only [Bool.and_eq_true, decide_eq_true_eq] at l
  obtain ⟨rfl, l⟩ := l
  split at l
  · cases l
  rename_i s source
  cases of_decide_eq_true l
  exact ⟨plan, fs, ⟨p, prepare_source p, read, source, om, by simp only [SourceStatementV11.pendingOf, p], ks,
    prepare_reads p⟩, cov ▸ v⟩

end RankingStatementV11
