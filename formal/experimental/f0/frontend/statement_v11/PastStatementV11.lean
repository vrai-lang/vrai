import TemporalStatementV11
import V11Past

/-!
# The v1.1 source statement with properties of the past and deadlines

Unsigned and experimental. `TemporalStatementV11.Claim` lists every property of the source, and calls those
"unsupported" that it has no meaning for. The claim here is that claim, with a list of the ones that `V11Past` reads
nevertheless, and with two more outcomes about them.

- `asked` is unchanged. `timed` has the properties that are judged here, each with what it asks: the past, or a deadline
  with the number of changes that the source writes. Each of them is unsupported in `asked` (`timed_unread`), so no
  property has two meanings.
- An older outcome is exactly the older claim (`claim_older`). It decides none of these properties.
- That properties hold includes that the model is safe and that the older ones among them hold (`claim_below`). That one
  fails leaves every other property and every refinement open.
- `properties` stays an omission as long as one of its entries is open. `expect` always stays: it is not judged here, and
  no outcome is evidence for it or takes evidence from it.

This file and what it imports have the meaning of a claim. No checker of certificates is among them.
-/

namespace PastStatementV11
open Surface F0.V11
open F0.Loading (Plan)
open SourceDraft (Setting Scope)
open SourceStatementV11 (slots)
open StepStatementV11 (uncovered Reads scopeOf scopeOf_omitted)
open RefineStatementV11 (settingFor Obligation.brief)
open TemporalStatementV11 (retained_other property_uncovered)

inductive Outcome where
  /-- What `TemporalStatementV11` says. Every property that is judged here stays open. -/
  | older (out : TemporalStatementV11.Outcome)
  /-- The model is safe, the properties `ks` of `TemporalStatementV11` hold, and so do the properties `ps` that are judged
  here. -/
  | holds (ks ps : List Occurrence)
  /-- This property, which is judged here, fails on the behavior of a lasso. -/
  | refuted (k : Occurrence) (l : Loop V)

/-- Does the outcome decide the property at this place? -/
def Outcome.decides : Outcome → Occurrence → Bool
  | .older out, k => out.decides k
  | .holds ks ps, k => k ∈ ks || k ∈ ps
  | .refuted k _, k' => k' = k

/-- The older outcome that leaves the same refinements open. -/
def Outcome.below : Outcome → TemporalStatementV11.Outcome
  | .older out => out
  | .holds ks _ => .holds ks
  | .refuted k l => .refuted k l

/-- The properties that the outcome leaves open, in source order. -/
def leaves (out : Outcome) (asked : List (Occurrence × AskedT)) : List Occurrence :=
  (asked.map (·.1)).filter (!out.decides ·)

/-- What the outcome does not cover, by the rule of `TemporalStatementV11` for the properties that are open here. -/
def retained (p : Plan) (requests : List (Occurrence × Standing)) (pending : List Request)
    (asked : List (Occurrence × AskedT)) (out : Outcome) : List Setting :=
  (RefineStatementV11.retained p requests pending).filter (!TemporalStatementV11.covers asked (leaves out asked) pending ·)

/-- How a claim must describe the model that the source gives. All but `timed` and the scope is as in
`TemporalStatementV11`. -/
structure Describes (g : Graph) (m : String) (scope : Scope) (constraints : List Setting) (steps : Option Listing)
    (requests : List (Occurrence × Standing)) (pending : List Request) (asked : List (Occurrence × AskedT))
    (timed : List (Occurrence × Kind)) (out : Outcome) (plan : Plan) (filters : List Filter) : Prop where
  below : TemporalStatementV11.Describes g m
    (scopeOf (TemporalStatementV11.retained plan requests pending asked out.below)) constraints steps requests pending
    asked out.below plan filters
  timed : ∃ js, timely g m = .ok js ∧ timed = js.map (·.brief)
  omissions : scope.omitted = retained plan requests pending asked out

def Verdict (g : Graph) (m : String) (scope : F0.Canonical.Coverage) : Outcome → Prop
  | .older out => TemporalStatementV11.Verdict g m scope out
  | .holds ks ps => SafeP g m scope ks ps
  | .refuted k l => ViolationP g m scope k l

def Claim (g : Graph) (m : String) (scope : Scope) (constraints : List Setting) (steps : Option Listing)
    (requests : List (Occurrence × Standing)) (pending : List Request) (asked : List (Occurrence × AskedT))
    (timed : List (Occurrence × Kind)) (out : Outcome) : Prop :=
  ∃ plan filters, Describes g m scope constraints steps requests pending asked timed out plan filters ∧
    Verdict g m (coverageOf plan) out

/-! ## Every property is accounted for -/

theorem mem_leaves {out asked k} : k ∈ leaves out asked ↔ (∃ a, (k, a) ∈ asked) ∧ out.decides k = false := by
  simp [leaves]

/-- **`properties` is an omission exactly as long as one of its entries is open.** -/
theorem properties_retained {g m scope ks ps rs pending asked ts out plan fs}
    (d : Describes g m scope ks ps rs pending asked ts out plan fs) {a} (ha : a ∈ asked) :
    ("properties", a.1.position) ∈ scope.omitted ↔ ∃ k ∈ leaves out asked, k.position = a.1.position := by
  rw [d.omissions, retained, List.mem_filter]
  have older := retained_other (rs := rs) (pending := pending) (property_uncovered d.below a ha) (by simp)
  have here : asked.any (·.1.position == a.1.position) = true := List.any_eq_true.mpr ⟨a, ha, by simp⟩
  simp only [older, true_and, TemporalStatementV11.covers, here]
  simp

/-- **`fairness` is one as long as a property or a refinement is open**, and if there is no property. -/
theorem fairness_retained {g m scope ks ps rs pending asked ts out plan fs i}
    (d : Describes g m scope ks ps rs pending asked ts out plan fs) (set : ("fairness", i) ∈ uncovered plan) :
    ("fairness", i) ∈ scope.omitted ↔ asked = [] ∨ leaves out asked ≠ [] ∨ pending ≠ [] := by
  rw [d.omissions, retained, List.mem_filter]
  simp only [retained_other (rs := rs) (pending := pending) set (by simp), true_and, TemporalStatementV11.covers]
  cases asked <;> cases pending <;> cases h : leaves out _ <;> simp_all [leaves]

/-- **Every other setting stays**, as in the older claims. -/
theorem others_retained {g m scope ks ps rs pending asked ts out plan fs} {x : Setting}
    (d : Describes g m scope ks ps rs pending asked ts out plan fs) (p : x.1 ≠ "properties") (f : x.1 ≠ "fairness") :
    x ∈ scope.omitted ↔ x ∈ RefineStatementV11.retained plan rs pending := by
  rw [d.omissions, retained, List.mem_filter]
  simp [TemporalStatementV11.covers, p, f]

/-- **`expect` is never covered**, whatever the outcome is. -/
theorem expect_retained {g m scope ks ps rs pending asked ts out plan fs i}
    (d : Describes g m scope ks ps rs pending asked ts out plan fs) (set : ("expect", i) ∈ uncovered plan) :
    ("expect", i) ∈ scope.omitted :=
  (others_retained d (by simp) (by simp)).mpr (retained_other set (by simp))

/-- **What is judged here had no meaning before.** Each such property is one of the source, and the older reader calls
it unsupported. -/
theorem timed_unread {g m scope ks ps rs pending asked ts out plan fs}
    (d : Describes g m scope ks ps rs pending asked ts out plan fs) :
    ∀ t ∈ ts, ∃ a, (t.1, a) ∈ asked ∧ a.unread = true := by
  obtain ⟨js, read, rfl⟩ := d.timed
  obtain ⟨f, as, all, rfl⟩ := d.below.properties
  intro t ht
  obtain ⟨j, hj, rfl⟩ := List.mem_map.mp ht
  obtain ⟨a, ha, open_, _, _, _, _, _, runs⟩ := (timely_reads d.below.prepared all read).2 j hj
  exact ⟨a.asked, List.mem_map.mpr ⟨a, ha, by simp [Answer.brief, JudgedP.brief, runs.place]⟩, open_⟩

/-- No two of them have the same place, so an outcome names one of them. -/
theorem timed_distinct {g m scope ks ps rs pending asked ts out plan fs}
    (d : Describes g m scope ks ps rs pending asked ts out plan fs) : (ts.map (·.1)).Nodup := by
  obtain ⟨js, read, rfl⟩ := d.timed
  simpa [JudgedP.brief, Function.comp_def] using timely_distinct read

/-! ## The older statement -/

/-- **Preservation.** An older outcome is the older claim, with the same scope, and leaves open every property that is
judged here. So nothing that was proved before is lost, changed or promoted. -/
theorem claim_older {g m scope ks ps rs pending asked ts o} :
    Claim g m scope ks ps rs pending asked ts (.older o) ↔
      TemporalStatementV11.Claim g m scope ks ps rs pending asked o ∧
        ∃ js, timely g m = .ok js ∧ ts = js.map (·.brief) := by
  constructor
  · rintro ⟨plan, fs, ⟨b, t, om⟩, v⟩
    exact ⟨⟨plan, fs, ⟨b.prepared, b.source, b.refines, b.properties, om, b.slots, b.steps, b.reads⟩, v⟩, t⟩
  · rintro ⟨⟨plan, fs, b, v⟩, t⟩
    exact ⟨plan, fs, ⟨⟨b.prepared, b.source, b.refines, b.properties, scopeOf_omitted _, b.slots, b.steps, b.reads⟩, t,
      b.omissions⟩, v⟩

/-- **Projection.** If properties hold, the older statement says so of the older ones among them, and that the model is
safe. It keeps the settings that are covered only here among its omissions. -/
theorem claim_below {g m scope ks ps rs pending asked ts hs ls}
    (h : Claim g m scope ks ps rs pending asked ts (.holds hs ls)) :
    ∃ scope', TemporalStatementV11.Claim g m scope' ks ps rs pending asked (.holds hs) ∧
      ∀ x, x ∈ scope.omitted → x ∈ scope'.omitted := by
  obtain ⟨plan, fs, d, v⟩ := h
  refine ⟨_, ⟨plan, fs, d.below, safeT_of_safeP v⟩, fun x hx => ?_⟩
  rw [d.omissions, retained, List.mem_filter] at hx
  rw [scopeOf_omitted, TemporalStatementV11.retained, List.mem_filter]
  refine ⟨hx.1, ?_⟩
  have fewer : ∀ k ∈ leaves (.holds hs ls) asked, k ∈ TemporalStatementV11.leaves (.holds hs) asked := by
    intro k hk
    obtain ⟨mem, no⟩ := mem_leaves.mp hk
    refine TemporalStatementV11.mem_leaves.mpr ⟨mem, ?_⟩
    simp only [Outcome.decides, Bool.or_eq_false_iff] at no
    simpa [TemporalStatementV11.Outcome.decides] using no.1
  have no := hx.2
  simp only [Bool.not_eq_true', TemporalStatementV11.covers, Bool.or_eq_false_iff, Bool.and_eq_false_iff, Bool.not_eq_false',
    List.any_eq_true] at no ⊢
  refine ⟨no.1.imp id fun ⟨k, hk, e⟩ => ⟨k, fewer k hk, e⟩, ?_⟩
  rcases no.2 with (a | a) | a
  · exact .inl (.inl a)
  · refine .inl (.inr ?_)
    cases h : leaves (.holds hs ls) asked with
    | nil => simp [h] at a
    | cons k rest =>
      have some_ := fewer k (by rw [h]; exact List.mem_cons_self)
      refine Bool.eq_false_iff.mpr fun e => ?_
      have none : TemporalStatementV11.leaves (.holds hs) asked = [] := List.isEmpty_iff.mp e
      rw [none] at some_
      cases some_
  · exact .inr a

/-! ## What the claims say of each other -/

/-- The scope and every list are functions of the source and the outcome. -/
theorem claim_fixed {g m scope scope' ks ks' ps ps' rs rs' pending pending' asked asked' ts ts' out}
    (a : Claim g m scope ks ps rs pending asked ts out) (b : Claim g m scope' ks' ps' rs' pending' asked' ts' out) :
    scope = scope' ∧ ks = ks' ∧ ps = ps' ∧ rs = rs' ∧ pending = pending' ∧ asked = asked' ∧ ts = ts' := by
  obtain ⟨p, fs, d, _⟩ := a
  obtain ⟨q, gs, e, _⟩ := b
  cases d.below.prepared.symm.trans e.below.prepared
  obtain ⟨xs, all, rfl, rfl⟩ := d.below.refines
  obtain ⟨ys, all', rfl, rfl⟩ := e.below.refines
  cases all.symm.trans all'
  obtain ⟨_, _, has, rfl⟩ := d.below.properties
  obtain ⟨_, _, has', rfl⟩ := e.below.properties
  cases has.symm.trans has'
  obtain ⟨_, read, rfl⟩ := d.timed
  obtain ⟨_, read', rfl⟩ := e.timed
  cases read.symm.trans read'
  refine ⟨?_, d.below.slots.trans e.below.slots.symm, Except.ok.inj (d.below.steps.symm.trans e.below.steps), rfl, rfl,
    rfl, rfl⟩
  have same := d.omissions.trans e.omissions.symm
  cases scope <;> cases scope' <;> simp_all [Scope.omitted]

/-- **Never both.** A property that a claim says holds fails in no other claim, under any description. -/
theorem claim_exclusive {g m scope scope' ks ks' ps ps' rs rs' pending pending' asked asked' ts ts' hs ls k l}
    (a : Claim g m scope ks ps rs pending asked ts (.holds hs ls)) (mem : k ∈ ls) :
    ¬ Claim g m scope' ks' ps' rs' pending' asked' ts' (.refuted k l) := by
  obtain ⟨_, _, _, s⟩ := a
  rintro ⟨_, _, _, v⟩
  exact exclusiveP s mem v

/-- Nor does an older one that it says holds. -/
theorem claim_exclusive_older {g m scope scope' ks ks' ps ps' rs rs' pending pending' asked asked' ts ts' hs ls k l}
    (a : Claim g m scope ks ps rs pending asked ts (.holds hs ls)) (mem : k ∈ hs) :
    ¬ Claim g m scope' ks' ps' rs' pending' asked' ts' (.older (.refuted k l)) := by
  obtain ⟨_, below, _⟩ := claim_below a
  exact fun b => TemporalStatementV11.claim_exclusive below mem (claim_older.mp b).1

/-- Nor has the model a failure of a state, a step or a refinement. -/
theorem claim_exclusive_states {g m scope scope' ks ks' ps ps' rs rs' pending pending' asked asked' ts ts' hs ls o}
    (a : Claim g m scope ks ps rs pending asked ts (.holds hs ls))
    (b : Claim g m scope' ks' ps' rs' pending' asked' ts' (.older (.states o))) : o = .safe := by
  obtain ⟨_, below, _⟩ := claim_below a
  exact TemporalStatementV11.claim_exclusive_states below (claim_older.mp b).1

theorem judged_timed {g m scope ks ps rs pending asked ts out plan fs c j}
    (d : Describes g m scope ks ps rs pending asked ts out plan fs) (read : readP g m = .ok c) (hj : j ∈ c.judged) :
    (j.at_, j.form.kind) ∈ ts := by
  obtain ⟨js, all, rfl⟩ := d.timed
  cases all.symm.trans (readP_parts read).2
  exact List.mem_map.mpr ⟨j, hj, rfl⟩

/-- A claim that a property fails names one that is judged here. -/
theorem claim_refuted {g m scope ks ps rs pending asked ts k l}
    (h : Claim g m scope ks ps rs pending asked ts (.refuted k l)) : ∃ x, (k, x) ∈ ts := by
  obtain ⟨_, _, d, c, bound, j, hj, rfl, _⟩ := h
  exact ⟨_, judged_timed d bound.1 hj⟩

/-- So does a claim that some hold, for each of them. -/
theorem claim_holds {g m scope ks ps rs pending asked ts hs ls}
    (h : Claim g m scope ks ps rs pending asked ts (.holds hs ls)) : ∀ k ∈ ls, ∃ x, (k, x) ∈ ts := by
  obtain ⟨_, _, d, c, bound, _, holds⟩ := h
  intro k hk
  obtain ⟨j, hj, rfl, _⟩ := holds k hk
  exact ⟨_, judged_timed d bound.1 hj⟩

/-- A property that fails leaves open every other one, and every refinement. -/
theorem open_refuted {g m scope ks ps rs pending asked ts k l plan fs}
    (d : Describes g m scope ks ps rs pending asked ts (.refuted k l) plan fs) :
    (∀ a ∈ asked, a.1 ≠ k → a.1 ∈ leaves (.refuted k l) asked) ∧ requests g m = .ok pending :=
  ⟨fun a ha no => mem_leaves.mpr ⟨⟨a.2, ha⟩, by simpa [Outcome.decides] using no⟩,
    (TemporalStatementV11.open_refuted d.below).2⟩

/-- **Full.** A claim that omits nothing has decided every property and left no refinement open. -/
theorem recover_full {g m ks ps rs pending asked ts out}
    (h : Claim g m .Full ks ps rs pending asked ts out) : (∀ a ∈ asked, out.decides a.1 = true) ∧ pending = [] := by
  obtain ⟨plan, fs, d, _⟩ := h
  constructor
  · intro a ha
    refine Decidable.byContradiction fun no => ?_
    have no := Bool.not_eq_true _ |>.mp no
    have := (properties_retained d ha).mpr ⟨a.1, mem_leaves.mpr ⟨⟨a.2, ha⟩, no⟩, rfl⟩
    simp [Scope.omitted] at this
  · refine List.eq_nil_iff_forall_not_mem.mpr fun q hq => ?_
    have older := TemporalStatementV11.describes_older d.below
    obtain ⟨r, hr, place⟩ := RefineStatementV11.pending_requested older q hq
    have := (RefineStatementV11.refines_retained older hr).mpr ⟨q, hq, by rw [place]⟩
    rw [scopeOf_omitted, ← others_retained d (by simp [settingFor]) (by simp [settingFor])] at this
    simp [Scope.omitted] at this

/-! ## Claims from proofs -/

/-- The refinements that a claim leaves open. -/
def pendingOf (g : Graph) (m : String) (out : Outcome) : List Request := TemporalStatementV11.pendingOf g m out.below

/-- What the source must be asked before a proof is a claim. The kernel evaluates it. -/
def describes (g : Graph) (m : String) (scope : Scope) (constraints : List Setting) (steps : Option Listing)
    (requests : List (Occurrence × Standing)) (asked : List (Occurrence × AskedT)) (timed : List (Occurrence × Kind))
    (coverage : F0.Canonical.Coverage) (out : Outcome) : Bool :=
  match prepare g m, placed g m .finite, answers g m, timely g m with
  | .ok (plan, fs), .ok xs, .ok (_, as), .ok js =>
    decide (requests = xs.map (Obligation.brief ·.1)) && decide (asked = as.map (·.brief)) &&
      decide (timed = js.map (·.brief)) &&
      decide (scope.omitted =
        retained plan requests (RefineStatementV11.leaves out.below.older (xs.map (·.1))) asked out) &&
      decide (constraints = slots fs) && decide (coverageOf plan = coverage) &&
      match listing plan m with | .ok l => decide (l = steps) | .error _ => false
  | _, _, _, _ => false

theorem claim {g m scope constraints steps requests asked timed coverage out}
    (d : describes g m scope constraints steps requests asked timed coverage out = true)
    (v : Verdict g m coverage out) :
    Claim g m scope constraints steps requests (pendingOf g m out) asked timed out := by
  unfold describes at d
  split at d
  · rename_i plan fs xs f as js p all has read
    simp only [Bool.and_eq_true, decide_eq_true_eq] at d
    obtain ⟨⟨⟨⟨⟨⟨rs, ask⟩, ts⟩, om⟩, ks⟩, cov⟩, l⟩ := d
    split at l
    · rename_i l' e
      have open_ : pendingOf g m out = RefineStatementV11.leaves out.below.older (xs.map (·.1)) := by
        simp only [pendingOf, TemporalStatementV11.pendingOf, RefineStatementV11.pendingOf, all]
      exact ⟨plan, fs, ⟨⟨p, prepare_source p, ⟨xs, all, rs, open_⟩, ⟨f, as, has, ask⟩, scopeOf_omitted _, ks,
        of_decide_eq_true l ▸ e, StepStatementV11.prepare_reads p⟩, ⟨js, read, ts⟩, by rw [open_]; exact om⟩, cov ▸ v⟩
    · cases l
  · cases d

end PastStatementV11
