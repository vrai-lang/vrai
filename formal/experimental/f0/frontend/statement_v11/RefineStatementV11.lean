import StepStatementV11
import V11Refine

/-!
# The v1.1 source statement with refinement maps

Unsigned and experimental. `StepStatementV11.Claim` lists each `refines` setting among what its outcome
does not cover. The claim here has every request of the source with what became of it, and its outcome is
about those that the route selects as well. A request that is not proved stays among the pending ones, with
its reason, and the setting stays an omission as long as one of its requests does.

Everything else is as in `StepStatementV11`, which does not change. Without a request the two claims say
the same (`claim_free`). With one, a claim here about the states or the steps gives the older one,
omission and all (`claim_steps`), and the route of the states gives nothing more (`claim_states`).
-/

namespace RefineStatementV11
open Surface F0.V11
open F0.Loading (Plan Pending)
open SourceDraft (Setting Scope omitted)
open SourceStatementV11 (slots)
open StepStatementV11 (uncovered Reads scopeOf scopeOf_omitted mem_omitted settingOf)

inductive Outcome where
  /-- The model is safe, its steps satisfy the step properties, and every selected request holds. -/
  | safe
  /-- A state fails, with the meaning of `StepStatementV11`. -/
  | violation (trace : List V) (failure : SourceSem.Failure)
  /-- A step fails, with the meaning of `StepStatementV11`. -/
  | stepViolation (trace : List V) (failure : StepFailure)
  /-- The request that the failure names does not hold, last state first. The constraints may exclude the
  last state, and a start is the last state of its trace. -/
  | refinementViolation (trace : List V) (failure : RefineFailure)

/-- Does the outcome decide this request? A failure of the request decides that one and no other. A failure
of a state or a step decides none. -/
def Outcome.decides : Outcome → Obligation → Bool
  | .safe, o => o.standing = .selected
  | .refinementViolation _ f, o => o.request.at_ = f.at_
  | _, _ => false

/-- The requests that the outcome leaves open, in source order. -/
def leaves (out : Outcome) (os : List Obligation) : List Request :=
  (os.filter (!out.decides ·)).map (·.request)

/-- What a claim lists of an obligation: which request, and what the route makes of it. -/
def Obligation.brief (o : Obligation) : Occurrence × Standing := (o.request.at_, o.standing)

/-- The setting that a request is in, as a claim names it. -/
def settingFor (at_ : Occurrence) : Setting := ("refines", at_.position)

/-- What the outcome does not cover: what the step statement does not, but for a setting none of whose
requests is open. -/
def retained (p : Plan) (requests : List (Occurrence × Standing)) (pending : List Request) : List Setting :=
  (uncovered p).filter fun x =>
    !requests.any (fun r => settingFor r.1 = x) || pending.any (fun q => settingFor q.at_ = x)

/-- How a claim must describe the model that the source gives. `requests` has every request of the source in
its order, and `pending` those that the outcome leaves open, each with its spec, its map and its files. -/
structure Describes (g : Graph) (m : String) (route : Route) (scope : Scope) (constraints : List Setting)
    (properties : Option Listing) (requests : List (Occurrence × Standing)) (pending : List Request)
    (out : Outcome) (plan : Plan) (filters : List Filter) : Prop where
  prepared : prepare g m = .ok (plan, filters)
  source : plan.source = g
  asked : ∃ xs, placed g m route = .ok xs ∧ requests = xs.map (Obligation.brief ·.1) ∧
    pending = leaves out (xs.map (·.1))
  omissions : scope.omitted = retained plan requests pending
  slots : constraints = slots filters
  steps : listing plan m = .ok properties
  reads : Reads m plan filters

/-- The coverage is that of the state semantics, as in `StepStatementV11`. -/
def Verdict (g : Graph) (m : String) (route : Route) (scope : F0.Canonical.Coverage) : Outcome → Prop
  | .safe => SafeR g m route scope
  | .violation tr f => ViolationC g m scope tr f
  | .stepViolation tr f => ViolationS g m scope tr f
  | .refinementViolation tr f => ViolationR g m route scope tr f

def Claim (g : Graph) (m : String) (route : Route) (scope : Scope) (constraints : List Setting)
    (properties : Option Listing) (requests : List (Occurrence × Standing)) (pending : List Request)
    (out : Outcome) : Prop :=
  ∃ plan filters, Describes g m route scope constraints properties requests pending out plan filters ∧
    Verdict g m route (coverageOf plan) out

/-- An outcome of the step statement, as one of this. -/
def lift : StepStatementV11.Outcome → Outcome
  | .safe => .safe
  | .violation tr f => .violation tr f
  | .stepViolation tr f => .stepViolation tr f

/-! ## Every request is accounted for -/

theorem leaves_all {out os} (h : ∀ o ∈ os, out.decides o = false) : leaves out os = os.map (·.request) := by
  rw [leaves, List.filter_eq_self.mpr fun o ho => by rw [h o ho]; rfl]

theorem mem_leaves {out os q} : q ∈ leaves out os ↔ ∃ o ∈ os, out.decides o = false ∧ o.request = q := by
  simp [leaves, and_assoc]

/-- The requests are those of the source, in its order, and each open one is among them. -/
theorem claim_requests {g m route scope ks ps rs pending out plan fs}
    (d : Describes g m route scope ks ps rs pending out plan fs) :
    ∃ qs, requests g m = .ok qs ∧ qs.map (·.pending) = plan.pending ∧ rs.map (·.1) = qs.map (·.at_) ∧
      pending.Sublist qs := by
  obtain ⟨xs, all, rfl, rfl⟩ := d.asked
  obtain ⟨read, _⟩ := placed_fits d.prepared all
  refine ⟨_, read, (requests_pending d.prepared read).1, by simp [Obligation.brief, Function.comp_def], ?_⟩
  rw [show xs.map (·.1.request) = (xs.map (·.1)).map (·.request) by simp [Function.comp_def]]
  exact List.filter_sublist.map _

/-- Two requests of a claim never have the same occurrence, so a failure names one of them. -/
theorem claim_distinct {g m route scope ks ps rs pending out plan fs}
    (d : Describes g m route scope ks ps rs pending out plan fs) : (rs.map (·.1)).Nodup := by
  obtain ⟨_, read, _, places, _⟩ := claim_requests d
  rw [places]
  exact requests_distinct d.prepared read

/-- A safe claim leaves open exactly the requests that the route does not select. -/
theorem open_safe {g m route scope ks ps rs pending plan fs}
    (d : Describes g m route scope ks ps rs pending .safe plan fs) (k : Occurrence) :
    (∃ q ∈ pending, q.at_ = k) ↔ ∃ s, (k, s) ∈ rs ∧ s ≠ .selected := by
  obtain ⟨xs, _, rfl, rfl⟩ := d.asked
  simp only [mem_leaves, List.mem_map, Obligation.brief, Outcome.decides, decide_eq_false_iff_not]
  constructor
  · rintro ⟨_, ⟨o, ⟨x, hx, rfl⟩, no, rfl⟩, rfl⟩
    exact ⟨_, ⟨x, hx, rfl⟩, no⟩
  · rintro ⟨_, ⟨x, hx, e⟩, no⟩
    cases e
    exact ⟨_, ⟨_, ⟨x, hx, rfl⟩, no, rfl⟩, rfl⟩

/-- A claim that a request fails leaves open every other one, selected or not. -/
theorem open_failed {g m route scope ks ps rs pending tr f plan fs}
    (d : Describes g m route scope ks ps rs pending (.refinementViolation tr f) plan fs) (k : Occurrence) :
    (∃ q ∈ pending, q.at_ = k) ↔ k ∈ rs.map (·.1) ∧ k ≠ f.at_ := by
  obtain ⟨xs, _, rfl, rfl⟩ := d.asked
  simp only [mem_leaves, List.mem_map, Obligation.brief, Outcome.decides, decide_eq_false_iff_not]
  constructor
  · rintro ⟨_, ⟨o, ⟨x, hx, rfl⟩, no, rfl⟩, rfl⟩
    exact ⟨⟨_, ⟨x, hx, rfl⟩, rfl⟩, no⟩
  · rintro ⟨⟨_, ⟨x, hx, rfl⟩, rfl⟩, no⟩
    exact ⟨_, ⟨_, ⟨x, hx, rfl⟩, no, rfl⟩, rfl⟩

/-- Every other failure leaves all of them open. -/
theorem open_lifted {g m route scope ks ps rs pending out plan fs}
    (d : Describes g m route scope ks ps rs pending (lift out) plan fs) (bad : out ≠ .safe) :
    requests g m = .ok pending := by
  obtain ⟨xs, all, _, rfl⟩ := d.asked
  rw [(placed_fits d.prepared all).1]
  cases out with
  | safe => exact absurd rfl bad
  | _ => rw [leaves_all fun _ _ => rfl, List.map_map]; rfl

/-- Each request is in a setting that the step statement does not cover. -/
theorem setting_uncovered {g m route scope ks ps rs pending out plan fs}
    (d : Describes g m route scope ks ps rs pending out plan fs) :
    ∀ r ∈ rs, settingFor r.1 ∈ uncovered plan := by
  obtain ⟨qs, read, pends, places, _⟩ := claim_requests d
  intro r hr
  obtain ⟨q, hq, place⟩ : ∃ q ∈ qs, q.at_ = r.1 := by
    have : r.1 ∈ qs.map (·.at_) := places ▸ List.mem_map.mpr ⟨r, hr, rfl⟩
    simpa using this
  refine List.mem_filter.mpr ⟨mem_omitted.mpr (.inr ⟨q.pending, ?_, ?_⟩), by simp [settingFor]⟩
  · exact pends ▸ List.mem_map.mpr ⟨q, hq, rfl⟩
  · rw [requests_position read q hq, place, settingFor]

theorem pending_requested {g m route scope ks ps rs pending out plan fs}
    (d : Describes g m route scope ks ps rs pending out plan fs) :
    ∀ q ∈ pending, ∃ r ∈ rs, r.1 = q.at_ := by
  obtain ⟨qs, _, _, places, sub⟩ := claim_requests d
  intro q hq
  have : q.at_ ∈ rs.map (·.1) := places ▸ List.mem_map.mpr ⟨q, sub.subset hq, rfl⟩
  simpa using this

/-- **A `refines` setting is an omission exactly as long as one of its requests is open.** -/
theorem refines_retained {g m route scope ks ps rs pending out plan fs}
    (d : Describes g m route scope ks ps rs pending out plan fs) {r} (hr : r ∈ rs) :
    settingFor r.1 ∈ scope.omitted ↔ ∃ q ∈ pending, q.at_.position = r.1.position := by
  rw [d.omissions, retained, List.mem_filter]
  have asked : rs.any (fun s => settingFor s.1 = settingFor r.1) = true :=
    List.any_eq_true.mpr ⟨r, hr, by simp⟩
  simp only [setting_uncovered d r hr, asked, Bool.not_true, Bool.false_or, true_and]
  simp [settingFor]

/-- **Nothing vanishes.** What the step statement omits, a claim omits as well, or it is a setting whose
requests the outcome decides, every one of them. -/
theorem accounted {g m route scope ks ps rs pending out plan fs}
    (d : Describes g m route scope ks ps rs pending out plan fs) (x : Setting) :
    x ∈ uncovered plan ↔ x ∈ scope.omitted ∨
      (∃ r ∈ rs, settingFor r.1 = x) ∧ ∀ q ∈ pending, settingFor q.at_ ≠ x := by
  rw [d.omissions, retained, List.mem_filter]
  constructor
  · intro h
    by_cases k : ∃ q ∈ pending, settingFor q.at_ = x
    · exact .inl ⟨h, by simp only [Bool.or_eq_true, List.any_eq_true, decide_eq_true_eq]; exact .inr k⟩
    · by_cases j : ∃ r ∈ rs, settingFor r.1 = x
      · exact .inr ⟨j, fun q hq e => k ⟨q, hq, e⟩⟩
      · refine .inl ⟨h, ?_⟩
        simp only [Bool.or_eq_true, Bool.not_eq_true', List.any_eq_false, decide_eq_true_eq]
        exact .inl fun r hr e => j ⟨r, hr, e⟩
  · rintro (h | ⟨⟨r, hr, rfl⟩, _⟩)
    · exact h.1
    · exact setting_uncovered d r hr

/-! ## What the claims say of each other -/

/-- The scope and every list are functions of the source, the route and the outcome. -/
theorem claim_fixed {g m route scope scope' ks ks' ps ps' rs rs' pending pending' out}
    (a : Claim g m route scope ks ps rs pending out) (b : Claim g m route scope' ks' ps' rs' pending' out) :
    scope = scope' ∧ ks = ks' ∧ ps = ps' ∧ rs = rs' ∧ pending = pending' := by
  obtain ⟨p, fs, d, _⟩ := a
  obtain ⟨q, gs, e, _⟩ := b
  cases d.prepared.symm.trans e.prepared
  obtain ⟨xs, all, rfl, rfl⟩ := d.asked
  obtain ⟨ys, all', rfl, rfl⟩ := e.asked
  cases all.symm.trans all'
  refine ⟨?_, d.slots.trans e.slots.symm, Except.ok.inj (d.steps.symm.trans e.steps), rfl, rfl⟩
  have same := d.omissions.trans e.omissions.symm
  cases scope <;> cases scope' <;> simp_all [Scope.omitted]

/-- The constraints, the step properties and the requests with their standings do not depend on the
outcome. So a request that fails cannot lose its standing. -/
theorem claim_standings {g m route scope scope' ks ks' ps ps' rs rs' pending pending' out out'}
    (a : Claim g m route scope ks ps rs pending out)
    (b : Claim g m route scope' ks' ps' rs' pending' out') : ks = ks' ∧ ps = ps' ∧ rs = rs' := by
  obtain ⟨p, fs, d, _⟩ := a
  obtain ⟨q, gs, e, _⟩ := b
  cases d.prepared.symm.trans e.prepared
  obtain ⟨xs, all, rfl, _⟩ := d.asked
  obtain ⟨ys, all', rfl, _⟩ := e.asked
  cases all.symm.trans all'
  exact ⟨d.slots.trans e.slots.symm, Except.ok.inj (d.steps.symm.trans e.steps), rfl⟩

/-- A model that is safe by a route has no failure by that route, under any description. -/
theorem claim_exclusive {g m route scope scope' ks ks' ps ps' rs rs' pending pending' out}
    (a : Claim g m route scope ks ps rs pending .safe)
    (b : Claim g m route scope' ks' ps' rs' pending' out) : out = .safe := by
  obtain ⟨_, _, _, s⟩ := a
  obtain ⟨_, _, _, v⟩ := b
  cases out with
  | safe => rfl
  | violation => exact absurd v (exclusiveR_state s)
  | stepViolation => exact absurd v (exclusiveR_step s)
  | refinementViolation => exact absurd v (exclusiveR s)

/-- By the other route it can only have a request that fails: the route of the states has not judged it,
and its claim says so. -/
theorem claim_exclusive_routes {g m route route' scope scope' ks ks' ps ps' rs rs' pending pending' out}
    (a : Claim g m route scope ks ps rs pending .safe)
    (b : Claim g m route' scope' ks' ps' rs' pending' (lift out)) : out = .safe := by
  obtain ⟨_, _, _, s⟩ := a
  obtain ⟨_, _, _, v⟩ := b
  cases out with
  | safe => rfl
  | violation => exact absurd v (exclusiveR_state s)
  | stepViolation => exact absurd v (exclusiveR_step s)

/-- A failure names a request of the source, and one that the route selects. -/
theorem claim_failed {g m route scope ks ps rs pending tr f}
    (h : Claim g m route scope ks ps rs pending (.refinementViolation tr f)) :
    route = .finite ∧ (f.at_, .selected) ∈ rs := by
  obtain ⟨plan, fs, d, v⟩ := h
  refine ⟨?_, ?_⟩
  · cases route with
    | finite => rfl
    | states => exact absurd v violationR_states
  · obtain ⟨c, bound, bad⟩ := v
    obtain ⟨before, r, after, e, place⟩ := bad.first
    obtain ⟨_, xs, all, standings, _⟩ := readR_parts bound.1
    obtain ⟨_, _, _, _, picked, _⟩ := attachedR d.prepared bound.1
    have mem : f.at_ ∈ c.selected := by rw [← picked, e, ← place]; simp
    obtain ⟨ys, all', rfl, _⟩ := d.asked
    cases all.symm.trans all'
    simp only [RefineContext.selected, List.mem_map, List.mem_filter, decide_eq_true_eq] at mem
    obtain ⟨⟨k, s⟩, ⟨hx, rfl⟩, rfl⟩ := mem
    rw [standings] at hx
    exact hx

/-- **Full.** A claim that omits nothing leaves no request open, and all that the state semantics leaves out
of the model is the setting of the step properties, which the claim names. -/
theorem recover_full {g m route ks ps rs pending out} (h : Claim g m route .Full ks ps rs pending out) :
    ∃ plan fs, Describes g m route .Full ks ps rs pending out plan fs ∧ pending = [] ∧
      ∀ e ∈ plan.view.metadata.excluded, (∃ l, ps = some l ∧ settingOf e = ("step_properties", l.position)) ∨
        ∃ r ∈ rs, settingFor r.1 = settingOf e := by
  obtain ⟨plan, fs, d, _⟩ := h
  refine ⟨plan, fs, d, ?_, fun e he => ?_⟩
  · refine List.eq_nil_iff_forall_not_mem.mpr fun q hq => ?_
    obtain ⟨r, hr, place⟩ := pending_requested d q hq
    have := (refines_retained d hr).mpr ⟨q, hq, by rw [place]⟩
    simp [Scope.omitted] at this
  · have out : settingOf e ∈ omitted plan := mem_omitted.mpr (.inl ⟨e, he, rfl⟩)
    by_cases name : (settingOf e).1 = "step_properties"
    · exact .inl ((StepStatementV11.listing_at d.steps).mp ⟨out, name⟩)
    · have := (accounted d (settingOf e)).mp (List.mem_filter.mpr ⟨out, by simpa using name⟩)
      simp only [Scope.omitted, List.not_mem_nil, false_or] at this
      exact .inr this.1

/-- A safe claim that omits nothing has every request of the source, and each holds. -/
theorem full_safe {g m route ks ps rs pending} (h : Claim g m route .Full ks ps rs pending .safe) :
    ∀ r ∈ rs, r.2 = .selected := by
  obtain ⟨plan, fs, d, none, _⟩ := recover_full h
  rintro ⟨k, s⟩ hr
  refine Decidable.byContradiction fun no => ?_
  obtain ⟨q, hq, _⟩ := (open_safe d k).mpr ⟨s, hr, no⟩
  simp [none] at hq

/-- With every request decided and nothing else uncovered, the scope is `Full`. -/
theorem full_of {g m route scope ks ps rs out plan fs}
    (d : Describes g m route scope ks ps rs [] out plan fs)
    (only : ∀ x ∈ uncovered plan, ∃ r ∈ rs, settingFor r.1 = x) : scope = .Full := by
  have none : scope.omitted = [] := by
    refine List.eq_nil_iff_forall_not_mem.mpr fun x hx => ?_
    rw [d.omissions, retained, List.mem_filter] at hx
    obtain ⟨r, hr, e⟩ := only x hx.1
    have asked : rs.any (fun r => settingFor r.1 = x) = true := List.any_eq_true.mpr ⟨r, hr, by simp [e]⟩
    simp [asked] at hx
  cases scope with
  | Full => rfl
  | Projected => simp [Scope.omitted] at none

/-! ## The step statement -/

theorem verdict_steps {g m route scope out} (h : Verdict g m route scope (lift out)) :
    StepStatementV11.Verdict g m scope out := by
  cases out with
  | safe => exact safeS_of_safeR h
  | violation => exact h
  | stepViolation => exact h

/-- A claim about the states or the steps is also one of the step statement, which leaves every request
open. So nothing that was proved before is lost or changed. -/
theorem claim_steps {g m route scope ks ps rs pending out}
    (h : Claim g m route scope ks ps rs pending (lift out)) :
    ∃ scope' all, StepStatementV11.Claim g m scope' ks ps all out ∧
      all.map (·.position) = rs.map (·.1.position) ∧
      ∀ x, x ∈ scope'.omitted ↔ x ∈ scope.omitted ∨
        (∃ r ∈ rs, settingFor r.1 = x) ∧ ∀ q ∈ pending, settingFor q.at_ ≠ x := by
  obtain ⟨plan, fs, d, v⟩ := h
  refine ⟨scopeOf (uncovered plan), plan.pending, ⟨plan, fs, ⟨d.prepared, d.source, scopeOf_omitted _, rfl,
    d.slots, d.steps, d.reads⟩, verdict_steps v⟩, ?_, fun x => ?_⟩
  · obtain ⟨qs, read, pends, places, _⟩ := claim_requests d
    have := congrArg (List.map Occurrence.position) places
    simp only [List.map_map, Function.comp_def] at this
    rw [this, ← pends, List.map_map]
    exact List.map_congr_left fun q hq => requests_position read q hq
  · rw [scopeOf_omitted]
    exact accounted d x

theorem retained_all {p : Plan} {rs : List (Occurrence × Standing)} {pending}
    (all : ∀ r ∈ rs, ∃ q ∈ pending, q.at_ = r.1) : retained p rs pending = uncovered p := by
  refine List.filter_eq_self.mpr fun x _ => ?_
  by_cases j : ∃ r ∈ rs, settingFor r.1 = x
  · obtain ⟨r, hr, rfl⟩ := j
    obtain ⟨q, hq, e⟩ := all r hr
    simp only [Bool.or_eq_true, List.any_eq_true, decide_eq_true_eq]
    exact .inr ⟨q, hq, by rw [e]⟩
  · simp only [Bool.or_eq_true, Bool.not_eq_true', List.any_eq_false, decide_eq_true_eq]
    exact .inl fun r hr e => j ⟨r, hr, e⟩

/-- **The route of the states.** It gives the step statement, with the same scope and outcome, and says of
every request that it was not asked. -/
theorem claim_states {g m scope ks ps qs out} (read : requests g m = .ok qs) :
    Claim g m .states scope ks ps (qs.map fun q => (q.at_, .unasked)) qs (lift out) ↔
      StepStatementV11.Claim g m scope ks ps (qs.map (·.pending)) out := by
  have all : placed g m .states = .ok (qs.map fun q => (⟨q, .unasked⟩, none)) := by simp [placed, read]
  have whole : ∀ p, retained p (qs.map fun q => (q.at_, Standing.unasked)) qs = uncovered p := fun p =>
    retained_all fun r hr => by
      obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hr
      exact ⟨q, hq, rfl⟩
  constructor
  · rintro ⟨plan, fs, d, v⟩
    exact ⟨plan, fs, ⟨d.prepared, d.source, d.omissions.trans (whole plan),
      (requests_pending d.prepared read).1, d.slots, d.steps, d.reads⟩, verdict_steps v⟩
  · rintro ⟨plan, fs, d, v⟩
    refine ⟨plan, fs, ⟨d.prepared, d.source, ⟨_, all, ?_, ?_⟩, d.omissions.trans (whole plan).symm, d.slots,
      d.steps, d.reads⟩, ?_⟩
    · simp [Obligation.brief, Function.comp_def]
    · rw [leaves_all, List.map_map, List.map_map]
      · simp [Function.comp_def]
      · intro o ho
        simp only [List.map_map, List.mem_map] at ho
        obtain ⟨q, _, rfl⟩ := ho
        cases out <;> rfl
    · cases out with
      | safe => exact (safeR_states read).mpr v
      | violation => exact v
      | stepViolation => exact v

/-- **Preservation.** For a model without requests, a claim here by either route is a claim of the step
statement, with the same scope, constraints, step properties and outcome. No request of it fails. -/
theorem claim_free {g m route scope ks ps rs pending out} (free : RefineFree g m) :
    Claim g m route scope ks ps rs pending out ↔
      rs = [] ∧ pending = [] ∧ ∃ o, out = lift o ∧ StepStatementV11.Claim g m scope ks ps [] o := by
  have none : placed g m route = .ok [] := by
    cases route <;> simp [placed, show requests g m = .ok [] from free]
  constructor
  · rintro ⟨plan, fs, d, v⟩
    obtain ⟨xs, all, rfl, rfl⟩ := d.asked
    cases none.symm.trans all
    refine ⟨rfl, rfl, ?_⟩
    have older : StepStatementV11.Describes g m scope ks ps [] plan fs :=
      ⟨d.prepared, d.source, d.omissions.trans (retained_all (by simp)),
        (requests_pending d.prepared free).1, d.slots, d.steps, d.reads⟩
    cases out with
    | safe => exact ⟨.safe, rfl, plan, fs, older, safeS_of_safeR v⟩
    | violation tr f => exact ⟨.violation tr f, rfl, plan, fs, older, v⟩
    | stepViolation tr f => exact ⟨.stepViolation tr f, rfl, plan, fs, older, v⟩
    | refinementViolation => exact absurd v (violationR_free free)
  · rintro ⟨rfl, rfl, o, rfl, plan, fs, d, v⟩
    refine ⟨plan, fs, ⟨d.prepared, d.source, ⟨[], none, rfl, by cases o <;> rfl⟩,
      d.omissions.trans (retained_all (by simp)).symm, d.slots, d.steps, d.reads⟩, ?_⟩
    cases o with
    | safe => exact (safeR_free free).mpr v
    | violation => exact v
    | stepViolation => exact v

/-! ## Claims from proofs -/

/-- The requests that a claim leaves open. A source that cannot be read has no claim. -/
def pendingOf (g : Graph) (m : String) (route : Route) (out : Outcome) : List Request :=
  match placed g m route with
  | .ok xs => leaves out (xs.map (·.1))
  | .error _ => []

/-- What the source must be asked before a proof is a claim. The kernel evaluates it. -/
def describes (g : Graph) (m : String) (route : Route) (scope : Scope) (constraints : List Setting)
    (properties : Option Listing) (requests : List (Occurrence × Standing))
    (coverage : F0.Canonical.Coverage) (out : Outcome) : Bool :=
  match prepare g m, placed g m route with
  | .ok (plan, fs), .ok xs =>
    decide (requests = xs.map (Obligation.brief ·.1)) &&
      decide (scope.omitted = retained plan requests (leaves out (xs.map (·.1)))) &&
      decide (constraints = slots fs) && decide (coverageOf plan = coverage) &&
      match listing plan m with | .ok l => decide (l = properties) | .error _ => false
  | _, _ => false

theorem claim {g m route scope constraints properties requests coverage out}
    (d : describes g m route scope constraints properties requests coverage out = true)
    (v : Verdict g m route coverage out) :
    Claim g m route scope constraints properties requests (pendingOf g m route out) out := by
  unfold describes at d
  split at d
  · rename_i plan fs xs p all
    simp only [Bool.and_eq_true, decide_eq_true_eq] at d
    obtain ⟨⟨⟨⟨rs, om⟩, ks⟩, cov⟩, l⟩ := d
    split at l
    · rename_i l' e
      have open_ : pendingOf g m route out = leaves out (xs.map (·.1)) := by simp only [pendingOf, all]
      exact ⟨plan, fs, ⟨p, prepare_source p, ⟨xs, all, rs, open_⟩, by rw [open_]; exact om, ks,
        of_decide_eq_true l ▸ e, StepStatementV11.prepare_reads p⟩, cov ▸ v⟩
    · cases l
  · cases d

end RefineStatementV11
