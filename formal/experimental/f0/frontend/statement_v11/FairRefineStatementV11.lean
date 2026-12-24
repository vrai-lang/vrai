import TemporalStatementV11
import V11FairRefine

/-!
# The v1.1 source statement with fair refinements

Unsigned and experimental. `TemporalStatementV11.Claim` leaves open every `refines` request whose spec states a
fairness, and with it the fairness of the model. The claim here has every request with what becomes of it, every
instance of the fairness of the model, and three more outcomes: some fair requests hold, a fair behavior breaks
a clause of one, or a start or a step of a judged one fails.

- An older outcome is exactly the older claim, with the same scope (`claim_older`). So nothing that was proved is
  promoted here.
- A `refines` setting stays an omission as long as one of its requests is open (`refines_retained`).
- `fairness` stays one as long as a property or a request is, or if no outcome was about it. It stays as well if a
  clause of the model has no instance, because its binders range over nothing (`fairness_retained`).
- That a request holds includes that the model is safe (`claim_below`). That one fails leaves every other one open.

This file and what it imports have the meaning of a claim. No checker of certificates is among them.
-/

namespace FairRefineStatementV11
open Surface F0.V11
open F0.Loading (Plan)
open SourceDraft (Setting Scope)
open SourceStatementV11 (slots)
open StepStatementV11 (uncovered Reads scopeOf scopeOf_omitted)
open RefineStatementV11 (settingFor Obligation.brief)

inductive Outcome where
  /-- What `TemporalStatementV11` says. Every request whose spec states a fairness stays open. -/
  | older (out : TemporalStatementV11.Outcome)
  /-- The model is safe, the properties `ps` hold, and so do the fair requests `ks`: their starts, their steps, and
  on every fair behavior each clause of the spec's fairness. -/
  | holds (ps ks : List Occurrence)
  /-- The behavior of the lasso is fair, and breaks instance `i` of the fairness that request `k` asks for. -/
  | refuted (k : Occurrence) (i : Nat) (l : Loop V)
  /-- A start or a step fails, for a judged request, last state first. -/
  | violation (trace : List V) (failure : RefineFailure)

/-- Does the outcome decide the request at this place, beyond what the older one decides? -/
def Outcome.settles : Outcome → Occurrence → Bool
  | .older _, _ => false
  | .holds _ ks, k => k ∈ ks
  | .refuted k _ _, k' => k' = k
  | .violation _ f, k' => k' = f.at_

/-- Is the outcome about the fair behaviors of the model, by a request? -/
def Outcome.fairly : Outcome → Bool
  | .holds _ ks => !ks.isEmpty
  | .refuted _ _ _ => true
  | _ => false

/-- The older outcome that leaves the same properties open. -/
def Outcome.below : Outcome → TemporalStatementV11.Outcome
  | .older out => out
  | .holds ps _ => .holds ps
  | _ => .states (.violation [] .deadlock)

/-- The requests that the outcome leaves open, in source order. -/
def leaves (out : Outcome) (os : List Obligation) : List Request :=
  (RefineStatementV11.leaves out.below.older os).filter (!out.settles ·.at_)

/-- What a claim lists of the fairness: each request with what becomes of it, and the fairness of the model,
which is read if a request needs it. -/
structure Fairs where
  owed : List (Occurrence × Owed)
  /-- Each clause of the model for each choice of values. -/
  model : List Instance
  /-- The clauses of the model without an instance. -/
  vacant : List Occurrence
  deriving DecidableEq

def fairsOf (x : Expansion) (rs : List Row) : Fairs := ⟨rs.map (·.brief), x.instances, x.vacant⟩

/-- Does the outcome cover the setting, beyond what the older one covers? -/
def covers (asked : List (Occurrence × AskedT)) (pending : List Request) (vacant : List Occurrence) (out : Outcome)
    (x : Setting) : Bool :=
  x.1 == "fairness" && out.fairly && (TemporalStatementV11.leaves out.below asked).isEmpty && pending.isEmpty &&
    vacant.isEmpty

/-- What the outcome does not cover. -/
def retained (p : Plan) (requests : List (Occurrence × Standing)) (pending : List Request)
    (asked : List (Occurrence × AskedT)) (vacant : List Occurrence) (out : Outcome) : List Setting :=
  (TemporalStatementV11.retained p requests pending asked out.below).filter (!covers asked pending vacant out ·)

/-- How a claim must describe the model that the source gives. `fairs` is new, and the rest is as in
`TemporalStatementV11`. -/
structure Describes (g : Graph) (m : String) (scope : Scope) (constraints : List Setting) (steps : Option Listing)
    (requests : List (Occurrence × Standing)) (fairs : Fairs) (pending : List Request)
    (asked : List (Occurrence × AskedT)) (out : Outcome) (plan : Plan) (filters : List Filter) : Prop where
  prepared : prepare g m = .ok (plan, filters)
  source : plan.source = g
  refines : ∃ xs, placed g m .finite = .ok xs ∧ requests = xs.map (Obligation.brief ·.1) ∧
    pending = leaves out (xs.map (·.1))
  fair : ∃ x rs, rows g m = .ok (x, rs) ∧ fairs = fairsOf x rs
  properties : ∃ f as, answers g m = .ok (f, as) ∧ asked = as.map (·.brief)
  omissions : scope.omitted = retained plan requests pending asked fairs.vacant out
  slots : constraints = slots filters
  steps : listing plan m = .ok steps
  reads : Reads m plan filters

def Verdict (g : Graph) (m : String) (scope : F0.Canonical.Coverage) : Outcome → Prop
  | .older out => TemporalStatementV11.Verdict g m scope out
  | .holds ps ks => SafeT g m scope ps ∧ SafeF g m scope ks
  | .refuted k i l => ViolationF g m scope k i l
  | .violation tr f => UnsafeF g m scope tr f

def Claim (g : Graph) (m : String) (scope : Scope) (constraints : List Setting) (steps : Option Listing)
    (requests : List (Occurrence × Standing)) (fairs : Fairs) (pending : List Request)
    (asked : List (Occurrence × AskedT)) (out : Outcome) : Prop :=
  ∃ plan filters, Describes g m scope constraints steps requests fairs pending asked out plan filters ∧
    Verdict g m (coverageOf plan) out

/-! ## The older statement -/

theorem describes_below {g m scope ks ps rs fs pending asked out plan filters}
    (d : Describes g m scope ks ps rs fs pending asked out plan filters) :
    ∃ older, (∀ q, q ∈ pending ↔ q ∈ older ∧ out.settles q.at_ = false) ∧
      TemporalStatementV11.Describes g m (scopeOf (TemporalStatementV11.retained plan rs older asked out.below)) ks ps
        rs older asked out.below plan filters := by
  obtain ⟨xs, all, requests, rfl⟩ := d.refines
  exact ⟨_, fun q => by simp [leaves],
    ⟨d.prepared, d.source, ⟨xs, all, requests, rfl⟩, d.properties, scopeOf_omitted _, d.slots, d.steps, d.reads⟩⟩

theorem leaves_older {o os} : leaves (.older o) os = RefineStatementV11.leaves o.older os :=
  List.filter_eq_self.mpr fun _ _ => rfl

theorem retained_older {p rs pending asked vacant o} :
    retained p rs pending asked vacant (.older o) = TemporalStatementV11.retained p rs pending asked o :=
  List.filter_eq_self.mpr fun x _ => by simp [covers, Outcome.fairly]

/-- **Preservation.** An older outcome is the older claim, with the same scope and the same open requests. So
nothing that was proved before is lost, changed or promoted. -/
theorem claim_older {g m scope ks ps rs fs pending asked o} :
    Claim g m scope ks ps rs fs pending asked (.older o) ↔
      TemporalStatementV11.Claim g m scope ks ps rs pending asked o ∧
        ∃ x rows', rows g m = .ok (x, rows') ∧ fs = fairsOf x rows' := by
  constructor
  · rintro ⟨plan, filters, d, v⟩
    obtain ⟨xs, all, requests, open_⟩ := d.refines
    exact ⟨⟨plan, filters, ⟨d.prepared, d.source, ⟨xs, all, requests, open_.trans leaves_older⟩, d.properties,
      d.omissions.trans retained_older, d.slots, d.steps, d.reads⟩, v⟩, d.fair⟩
  · rintro ⟨⟨plan, filters, d, v⟩, fair⟩
    obtain ⟨xs, all, requests, open_⟩ := d.refines
    exact ⟨plan, filters, ⟨d.prepared, d.source, ⟨xs, all, requests, open_.trans leaves_older.symm⟩, fair,
      d.properties, d.omissions.trans retained_older.symm, d.slots, d.steps, d.reads⟩, v⟩

/-- **Projection.** If fair requests hold, the older statement says of the model all that it can: it is safe, and
the same properties hold. It leaves the fair requests open. -/
theorem claim_below {g m scope ks ps rs fs pending asked hs is}
    (h : Claim g m scope ks ps rs fs pending asked (.holds hs is)) :
    ∃ scope' older, TemporalStatementV11.Claim g m scope' ks ps rs older asked (.holds hs) ∧
      ∀ q, q ∈ pending ↔ q ∈ older ∧ q.at_ ∉ is := by
  obtain ⟨plan, filters, d, v⟩ := h
  obtain ⟨older, open_, below⟩ := describes_below d
  exact ⟨_, older, ⟨plan, filters, below, v.1⟩, fun q => by simpa [Outcome.settles] using open_ q⟩

/-! ## Every request is accounted for -/

/-- The requests are those of the source, all of them and in its order. So are those with what becomes of them. -/
theorem claim_requests {g m scope ks ps rs fs pending asked out plan filters}
    (d : Describes g m scope ks ps rs fs pending asked out plan filters) :
    ∃ qs, requests g m = .ok qs ∧ rs.map (·.1) = qs.map (·.at_) ∧ fs.owed.map (·.1) = qs.map (·.at_) ∧
      ∀ q ∈ pending, q ∈ qs := by
  obtain ⟨older, open_, below⟩ := describes_below d
  obtain ⟨qs, read, _, places, sub⟩ := RefineStatementV11.claim_requests (TemporalStatementV11.describes_older below)
  obtain ⟨x, rows', all, rfl⟩ := d.fair
  have same := (rows_fits d.prepared all).1
  cases read.symm.trans same
  exact ⟨_, read, places, by simp [fairsOf, Row.brief, Function.comp_def],
    fun q hq => sub.subset ((open_ q).mp hq).1⟩

theorem claim_distinct {g m scope ks ps rs fs pending asked out plan filters}
    (d : Describes g m scope ks ps rs fs pending asked out plan filters) : (fs.owed.map (·.1)).Nodup := by
  obtain ⟨_, read, _, places, _⟩ := claim_requests d
  exact places ▸ requests_distinct d.prepared read

theorem mem_retained {g m scope ks ps rs fs pending asked out plan filters} {x : Setting}
    (d : Describes g m scope ks ps rs fs pending asked out plan filters) : x ∈ scope.omitted ↔
      (x ∈ RefineStatementV11.retained plan rs pending ∧
        TemporalStatementV11.covers asked (TemporalStatementV11.leaves out.below asked) pending x = false) ∧
      covers asked pending fs.vacant out x = false := by
  rw [d.omissions, retained, List.mem_filter, TemporalStatementV11.retained, List.mem_filter]
  simp

/-- **A `refines` setting is an omission exactly as long as one of its requests is open.** -/
theorem refines_retained {g m scope ks ps rs fs pending asked out plan filters}
    (d : Describes g m scope ks ps rs fs pending asked out plan filters) {r} (hr : r ∈ rs) :
    settingFor r.1 ∈ scope.omitted ↔ ∃ q ∈ pending, q.at_.position = r.1.position := by
  obtain ⟨_, _, below⟩ := describes_below d
  have set := RefineStatementV11.setting_uncovered (TemporalStatementV11.describes_older below) r hr
  have asked' : rs.any (fun s => settingFor s.1 = settingFor r.1) = true := List.any_eq_true.mpr ⟨r, hr, by simp⟩
  rw [mem_retained d, RefineStatementV11.retained, List.mem_filter]
  simp only [set, asked', Bool.not_true, Bool.false_or, true_and]
  simp [settingFor, covers, TemporalStatementV11.covers]

/-- **`fairness` is one as long as a property or a request is open.** Without a property it is one as well if no
outcome is about it, and if a clause of the model has no instance. -/
theorem fairness_retained {g m scope ks ps rs fs pending asked out plan filters i}
    (d : Describes g m scope ks ps rs fs pending asked out plan filters) (set : ("fairness", i) ∈ uncovered plan) :
    ("fairness", i) ∈ scope.omitted ↔ TemporalStatementV11.leaves out.below asked ≠ [] ∨ pending ≠ [] ∨
      (asked = [] ∧ (out.fairly = false ∨ fs.vacant ≠ [])) := by
  rw [mem_retained d]
  simp only [TemporalStatementV11.retained_other (rs := rs) (pending := pending) set (by simp), true_and, covers,
    TemporalStatementV11.covers]
  cases asked <;> cases pending <;> cases h : TemporalStatementV11.leaves out.below _ <;> cases out.fairly <;>
    cases fs.vacant <;> simp_all [TemporalStatementV11.leaves]

/-- **Every other setting stays**, as in the older claims: `expect` is one of them. -/
theorem others_retained {g m scope ks ps rs fs pending asked out plan filters} {x : Setting}
    (d : Describes g m scope ks ps rs fs pending asked out plan filters) (set : x ∈ uncovered plan)
    (p : x.1 ≠ "properties") (f : x.1 ≠ "fairness") (r : x.1 ≠ "refines") : x ∈ scope.omitted := by
  rw [mem_retained d]
  exact ⟨⟨TemporalStatementV11.retained_other set r, by simp [TemporalStatementV11.covers, p, f]⟩, by simp [covers, f]⟩

/-! ## What the claims say of each other -/

/-- The scope and every list are functions of the source and the outcome. -/
theorem claim_fixed {g m scope scope' ks ks' ps ps' rs rs' fs fs' pending pending' asked asked' out}
    (a : Claim g m scope ks ps rs fs pending asked out) (b : Claim g m scope' ks' ps' rs' fs' pending' asked' out) :
    scope = scope' ∧ ks = ks' ∧ ps = ps' ∧ rs = rs' ∧ fs = fs' ∧ pending = pending' ∧ asked = asked' := by
  obtain ⟨p, gs, d, _⟩ := a
  obtain ⟨q, hs, e, _⟩ := b
  cases d.prepared.symm.trans e.prepared
  obtain ⟨xs, all, rfl, rfl⟩ := d.refines
  obtain ⟨ys, all', rfl, rfl⟩ := e.refines
  cases all.symm.trans all'
  obtain ⟨_, _, row, rfl⟩ := d.fair
  obtain ⟨_, _, row', rfl⟩ := e.fair
  cases row.symm.trans row'
  obtain ⟨_, _, has, rfl⟩ := d.properties
  obtain ⟨_, _, has', rfl⟩ := e.properties
  cases has.symm.trans has'
  refine ⟨?_, d.slots.trans e.slots.symm, Except.ok.inj (d.steps.symm.trans e.steps), rfl, rfl, rfl, rfl⟩
  have same := d.omissions.trans e.omissions.symm
  cases scope <;> cases scope' <;> simp_all [Scope.omitted]

/-- **Never both.** No other claim breaks a clause of a request that holds, under any description. -/
theorem claim_exclusive {g m scope scope' ks ks' ps ps' rs rs' fs fs' pending pending' asked asked' hs is k i l}
    (a : Claim g m scope ks ps rs fs pending asked (.holds hs is)) (mem : k ∈ is) :
    ¬ Claim g m scope' ks' ps' rs' fs' pending' asked' (.refuted k i l) := by
  obtain ⟨_, _, _, _, s⟩ := a
  rintro ⟨_, _, _, v⟩
  exact exclusiveF s mem v

/-- Nor does a start or a step of it fail. -/
theorem claim_exclusive_unsafe {g m scope scope' ks ks' ps ps' rs rs' fs fs' pending pending' asked asked' hs is tr f}
    (a : Claim g m scope ks ps rs fs pending asked (.holds hs is))
    (b : Claim g m scope' ks' ps' rs' fs' pending' asked' (.violation tr f)) : f.at_ ∉ is := by
  obtain ⟨_, _, _, _, s⟩ := a
  obtain ⟨_, _, _, v⟩ := b
  exact (exclusiveF_steps s v).1

/-- The older failures are excluded as before. -/
theorem claim_exclusive_older {g m scope scope' ks ks' ps ps' rs rs' fs fs' pending pending' asked asked' hs is o}
    (a : Claim g m scope ks ps rs fs pending asked (.holds hs is))
    (b : Claim g m scope' ks' ps' rs' fs' pending' asked' (.older (.states o))) : o = .safe := by
  obtain ⟨_, _, below, _⟩ := claim_below a
  exact TemporalStatementV11.claim_exclusive_states below (claim_older.mp b).1

theorem judged_selected {g m scope ks ps rs fs pending asked out plan filters c f}
    (d : Describes g m scope ks ps rs fs pending asked out plan filters) (read : readF g m = .ok c)
    (hf : f ∈ c.judged) : (f.refined.at_, .selected f.goals.instances) ∈ fs.owed ∧ f.goals.vacant = [] := by
  obtain ⟨_, rs, all, standings, _⟩ := readF_parts read
  obtain ⟨_, _, all', rfl⟩ := d.fair
  cases all.symm.trans all'
  obtain ⟨_, _, _, _, _, _, each⟩ := attachedF d.prepared read
  obtain ⟨q, _, mem, full, _, _, _, _, _, _, runs, _⟩ := each f hf
  rw [runs.place]
  rw [standings] at mem
  exact ⟨mem, full⟩

/-- A claim that fair requests hold names requests of the source that are judged, each with every instance of
its spec's fairness. -/
theorem claim_holds {g m scope ks ps rs fs pending asked hs is}
    (h : Claim g m scope ks ps rs fs pending asked (.holds hs is)) :
    ∀ k ∈ is, ∃ goals, (k, .selected goals) ∈ fs.owed := by
  obtain ⟨_, _, d, _, c, bound, _, holds⟩ := h
  intro k hk
  obtain ⟨f, hf, rfl, _⟩ := holds k hk
  exact ⟨_, (judged_selected d bound.1 hf).1⟩

/-- So does one that a clause is broken, and the instance is one of them. -/
theorem claim_refuted {g m scope ks ps rs fs pending asked k i l}
    (h : Claim g m scope ks ps rs fs pending asked (.refuted k i l)) :
    ∃ goals, (k, .selected goals) ∈ fs.owed ∧ i < goals.length := by
  obtain ⟨_, _, d, c, bound, f, hf, rfl, x, clause, _⟩ := h
  refine ⟨_, (judged_selected d bound.1 hf).1, ?_⟩
  have := (List.getElem?_eq_some_iff.mp clause).1
  simpa [Expansion.fairness, clausesFrom_length] using this

/-- A clause that is broken leaves open every other request. -/
theorem open_refuted {g m scope ks ps rs fs pending asked k i l plan filters}
    (d : Describes g m scope ks ps rs fs pending asked (.refuted k i l) plan filters) :
    ∃ qs, requests g m = .ok qs ∧ ∀ q, q ∈ pending ↔ q ∈ qs ∧ q.at_ ≠ k := by
  obtain ⟨older, open_, below⟩ := describes_below d
  exact ⟨older, RefineStatementV11.open_lifted (out := .violation [] .deadlock)
    (TemporalStatementV11.describes_older below) (by simp), fun q => by simpa [Outcome.settles] using open_ q⟩

/-- **Full.** A claim that omits nothing has decided every property and leaves no request open. -/
theorem recover_full {g m ks ps rs fs pending asked out}
    (h : Claim g m .Full ks ps rs fs pending asked out) :
    (∀ a ∈ asked, out.below.decides a.1 = true) ∧ pending = [] := by
  obtain ⟨plan, filters, d, _⟩ := h
  have none : pending = [] := by
    refine List.eq_nil_iff_forall_not_mem.mpr fun q hq => ?_
    obtain ⟨_, open_, below⟩ := describes_below d
    obtain ⟨r, hr, place⟩ := RefineStatementV11.pending_requested (TemporalStatementV11.describes_older below) q
      ((open_ q).mp hq).1
    have := (refines_retained d hr).mpr ⟨q, hq, by rw [place]⟩
    simp [Scope.omitted] at this
  refine ⟨fun a ha => Decidable.byContradiction fun no => ?_, none⟩
  obtain ⟨_, _, below⟩ := describes_below d
  have set := TemporalStatementV11.property_uncovered below a ha
  have open_ : a.1 ∈ TemporalStatementV11.leaves out.below asked :=
    TemporalStatementV11.mem_leaves.mpr ⟨⟨a.2, ha⟩, by simpa using no⟩
  have : ("properties", a.1.position) ∈ Scope.Full.omitted := (mem_retained d).mpr
    ⟨⟨TemporalStatementV11.retained_other set (by simp), by
      simp only [TemporalStatementV11.covers, Bool.or_eq_false_iff]
      refine ⟨?_, by simp⟩
      have : (TemporalStatementV11.leaves out.below asked).any (·.position == a.1.position) = true :=
        List.any_eq_true.mpr ⟨_, open_, by simp⟩
      simp [this]⟩, by simp [covers]⟩
  simp [Scope.omitted] at this

/-- **A claim that requests hold and that omits nothing has all of them:** each is one without fairness that
holds, or a fair one that does. -/
theorem full_holds {g m ks ps rs fs pending asked hs is}
    (h : Claim g m .Full ks ps rs fs pending asked (.holds hs is)) : ∀ r ∈ rs, r.2 = .selected ∨ r.1 ∈ is := by
  have none := (recover_full h).2
  obtain ⟨plan, filters, d, _⟩ := h
  obtain ⟨_, open_, below⟩ := describes_below d
  rintro ⟨k, s⟩ hr
  refine Decidable.byContradiction fun no => ?_
  rw [not_or] at no
  obtain ⟨q, hq, rfl⟩ := (RefineStatementV11.open_safe (TemporalStatementV11.describes_older below) k).mpr ⟨s, hr, no.1⟩
  have := (open_ q).mpr ⟨hq, by simpa [Outcome.settles] using no.2⟩
  simp [none] at this

/-! ## Claims from proofs -/

/-- The requests that a claim leaves open. -/
def pendingOf (g : Graph) (m : String) (out : Outcome) : List Request :=
  match placed g m .finite with
  | .ok xs => leaves out (xs.map (·.1))
  | .error _ => []

/-- What the source must be asked before a proof is a claim. The kernel evaluates it. -/
def describes (g : Graph) (m : String) (scope : Scope) (constraints : List Setting) (steps : Option Listing)
    (requests : List (Occurrence × Standing)) (fairs : Fairs) (asked : List (Occurrence × AskedT))
    (coverage : F0.Canonical.Coverage) (out : Outcome) : Bool :=
  match prepare g m, placed g m .finite, rows g m, answers g m with
  | .ok (plan, fs), .ok xs, .ok (x, rs), .ok (_, as) =>
    decide (requests = xs.map (Obligation.brief ·.1)) && decide (fairs = fairsOf x rs) &&
      decide (asked = as.map (·.brief)) &&
      decide (scope.omitted = retained plan requests (leaves out (xs.map (·.1))) asked fairs.vacant out) &&
      decide (constraints = slots fs) && decide (coverageOf plan = coverage) &&
      match listing plan m with | .ok l => decide (l = steps) | .error _ => false
  | _, _, _, _ => false

theorem claim {g m scope constraints steps requests fairs asked coverage out}
    (d : describes g m scope constraints steps requests fairs asked coverage out = true)
    (v : Verdict g m coverage out) :
    Claim g m scope constraints steps requests fairs (pendingOf g m out) asked out := by
  unfold describes at d
  split at d
  · rename_i plan fs xs x rs f as p all row has
    simp only [Bool.and_eq_true, decide_eq_true_eq] at d
    obtain ⟨⟨⟨⟨⟨⟨req, fair⟩, ask⟩, om⟩, ks⟩, cov⟩, l⟩ := d
    split at l
    · rename_i l' e
      have open_ : pendingOf g m out = leaves out (xs.map (·.1)) := by simp only [pendingOf, all]
      exact ⟨plan, fs, ⟨p, prepare_source p, ⟨xs, all, req, open_⟩, ⟨x, rs, row, fair⟩, ⟨f, as, has, ask⟩,
        by rw [open_]; exact om, ks, of_decide_eq_true l ▸ e, StepStatementV11.prepare_reads p⟩, cov ▸ v⟩
    · cases l
  · cases d

end FairRefineStatementV11
