import FairRefineStatementV11
import V11Behavior

/-!
# The v1.1 source statement with one fairness for properties and requests

Unsigned and experimental. `FairRefineStatementV11.Claim` leaves open every property of a model whose fairness has a
binder, and every clause with a view. The claim here lists what one reading of the fairness gives (`Lists`): every
property and every request with what becomes of it, every instance, the clauses without one, and the clauses with a
view. Its new outcomes are about that reading.

- An older outcome is exactly the older claim, with the same scope (`claim_older`). So nothing that was proved is
  promoted here.
- `properties` and `refines` stay omissions as long as one of their entries is open (`properties_retained`,
  `refines_retained`).
- `fairness` stays one as long as a property or a request is open, if no outcome was about it, **or if a clause of the
  model has no instance**, with a property or without (`fairness_retained`). A clause whose binders range over nothing
  is never covered by what holds without it.
- `expect` and every other setting always stays (`others_retained`).
- That something holds includes that the model is safe (`claim_below`). That one thing fails leaves the rest open.

This file and what it imports have the meaning of a claim. No checker of certificates is among them.
-/

namespace BehaviorStatementV11
open Surface F0.V11
open F0.Loading (Plan)
open SourceDraft (Setting Scope)
open SourceStatementV11 (slots)
open StepStatementV11 (uncovered scopeOf scopeOf_omitted)
open RefineStatementV11 (settingFor Obligation.brief)

inductive Outcome where
  /-- What `FairRefineStatementV11` says, by the older readers. -/
  | older (out : FairRefineStatementV11.Outcome)
  /-- The model is safe, the properties `ps` hold, and so do the fair requests `ks`, all under one fairness. A fair
  behavior goes on from every reachable state. -/
  | holds (ps ks : List Occurrence)
  /-- The property `k` fails on the behavior of the lasso, which is a fair one. -/
  | refuted (k : Occurrence) (l : Loop V)
  /-- The behavior of the lasso is fair, and breaks instance `i` of the fairness that request `k` asks for. -/
  | broken (k : Occurrence) (i : Nat) (l : Loop V)
  /-- A start or a step fails, for a judged request, last state first. -/
  | violation (trace : List V) (failure : RefineFailure)

/-- Is the outcome one of the older statement? -/
def Outcome.old : Outcome → Bool
  | .older _ => true
  | _ => false

/-- Is the outcome about the fair behaviors of the model, as they are read here? -/
def Outcome.fairly : Outcome → Bool
  | .holds ps ks => !ps.isEmpty || !ks.isEmpty
  | .refuted _ _ | .broken _ _ _ => true
  | _ => false

/-- The older outcome that leaves the same properties and the same requests open. -/
def Outcome.below : Outcome → FairRefineStatementV11.Outcome
  | .older out => out
  | .holds ps ks => .holds ps ks
  | .refuted k l => .older (.refuted k l)
  | .broken k i l => .refuted k i l
  | .violation tr f => .violation tr f

/-- The properties that the outcome leaves open, in source order. -/
def unproved (out : Outcome) (asked : List (Occurrence × AskedT)) : List Occurrence :=
  TemporalStatementV11.leaves out.below.below asked

/-- What one reading of the fairness gives: each property and each request with what becomes of it, and the fairness
of the model that all of them are judged by. -/
structure Lists where
  asked : List (Occurrence × AskedT)
  owed : List (Occurrence × Owed)
  /-- Each clause of the model for each choice of values. -/
  model : List Instance
  /-- The clauses of the model without an instance. -/
  vacant : List Occurrence
  /-- The clauses of the model that watch a view. -/
  views : List Occurrence
  deriving DecidableEq

def listsOf (b : Behaviors) : Lists :=
  ⟨b.answers.map (·.brief), b.dues.map (·.brief), b.model.expansion.instances, b.model.expansion.vacant, b.model.views⟩

/-- Does the outcome cover the setting? -/
def covers (r : Lists) (pending : List Request) (out : Outcome) (x : Setting) : Bool :=
  (x.1 == "properties" && r.asked.any (·.1.position == x.2) && !(unproved out r.asked).any (·.position == x.2)) ||
    (x.1 == "fairness" && out.fairly && (unproved out r.asked).isEmpty && pending.isEmpty && r.vacant.isEmpty)

/-- What a new outcome does not cover. -/
def retained (p : Plan) (requests : List (Occurrence × Standing)) (pending : List Request) (r : Lists)
    (out : Outcome) : List Setting :=
  (RefineStatementV11.retained p requests pending).filter (!covers r pending out ·)

/-- The omissions of a claim. An older outcome has those of the older statement, from the older readers. -/
def Omits (g : Graph) (m : String) (p : Plan) (requests : List (Occurrence × Standing)) (pending : List Request)
    (r : Lists) (omitted : List Setting) : Outcome → Prop
  | .older o => ∃ f as x rs, answers g m = .ok (f, as) ∧ rows g m = .ok (x, rs) ∧
      omitted = FairRefineStatementV11.retained p requests pending (as.map (·.brief)) x.vacant o
  | out => omitted = retained p requests pending r out

/-- How a claim must describe the model that the source gives. `lists` is new, and the rest is as in
`FairRefineStatementV11`. -/
structure Describes (g : Graph) (m : String) (scope : Scope) (constraints : List Setting) (steps : Option Listing)
    (requests : List (Occurrence × Standing)) (lists : Lists) (pending : List Request) (out : Outcome) (plan : Plan)
    (filters : List Filter) : Prop where
  prepared : prepare g m = .ok (plan, filters)
  source : plan.source = g
  refines : ∃ xs, placed g m .finite = .ok xs ∧ requests = xs.map (Obligation.brief ·.1) ∧
    pending = FairRefineStatementV11.leaves out.below (xs.map (·.1))
  behaviors : ∃ b, behaviors g m = .ok b ∧ lists = listsOf b
  omissions : Omits g m plan requests pending lists scope.omitted out
  slots : constraints = slots filters
  steps : listing plan m = .ok steps
  setting : StepStatementV11.Reads m plan filters

def Verdict (g : Graph) (m : String) (scope : F0.Canonical.Coverage) : Outcome → Prop
  | .older out => FairRefineStatementV11.Verdict g m scope out
  | .holds ps ks => SafeB g m scope ps ks
  | .refuted k l => ViolationB g m scope k l
  | .broken k i l => BrokenB g m scope k i l
  | .violation tr f => UnsafeB g m scope tr f

def Claim (g : Graph) (m : String) (scope : Scope) (constraints : List Setting) (steps : Option Listing)
    (requests : List (Occurrence × Standing)) (lists : Lists) (pending : List Request) (out : Outcome) : Prop :=
  ∃ plan filters, Describes g m scope constraints steps requests lists pending out plan filters ∧
    Verdict g m (coverageOf plan) out

/-! ## The older statements -/

/-- **Preservation.** An older outcome is the older claim, with the same scope and the same open requests. So
nothing that was proved before is lost, changed or promoted. -/
theorem claim_older {g m scope ks ps rs r pending o} :
    Claim g m scope ks ps rs r pending (.older o) ↔
      (∃ fairs asked, FairRefineStatementV11.Claim g m scope ks ps rs fairs pending asked o) ∧
        ∃ b, behaviors g m = .ok b ∧ r = listsOf b := by
  constructor
  · rintro ⟨plan, filters, d, v⟩
    obtain ⟨f, as, x, rs', all, all', om⟩ := d.omissions
    exact ⟨⟨_, _, plan, filters, ⟨d.prepared, d.source, d.refines, ⟨x, rs', all', rfl⟩, ⟨f, as, all, rfl⟩, om, d.slots,
      d.steps, d.setting⟩, v⟩, d.behaviors⟩
  · rintro ⟨⟨fairs, asked, plan, filters, d, v⟩, b⟩
    obtain ⟨x, rs', all', rfl⟩ := d.fair
    obtain ⟨f, as, all, rfl⟩ := d.properties
    exact ⟨plan, filters, ⟨d.prepared, d.source, d.refines, b, ⟨f, as, x, rs', all, all', d.omissions⟩, d.slots,
      d.steps, d.reads⟩, v⟩

theorem describes_below {g m scope ks ps rs r pending out plan filters}
    (d : Describes g m scope ks ps rs r pending out plan filters) :
    ∃ older, (∀ q, q ∈ pending ↔ q ∈ older ∧ out.below.settles q.at_ = false) ∧
      RefineStatementV11.Describes g m .finite (scopeOf (RefineStatementV11.retained plan rs older)) ks ps rs older
        out.below.below.older plan filters := by
  obtain ⟨xs, all, requests, rfl⟩ := d.refines
  exact ⟨_, fun q => by simp [FairRefineStatementV11.leaves],
    ⟨d.prepared, d.source, ⟨xs, all, requests, rfl⟩, scopeOf_omitted _, d.slots, d.steps, d.setting⟩⟩

/-- **Projection.** If something holds, the statement without fairness says that the model is safe, and leaves the
fair requests open. -/
theorem claim_below {g m scope ks ps rs r pending hs is} (h : Claim g m scope ks ps rs r pending (.holds hs is)) :
    ∃ scope' older, RefineStatementV11.Claim g m .finite scope' ks ps rs older .safe ∧
      ∀ q, q ∈ pending ↔ q ∈ older ∧ q.at_ ∉ is := by
  obtain ⟨plan, filters, d, v⟩ := h
  obtain ⟨older, open_, below⟩ := describes_below d
  exact ⟨_, older, ⟨plan, filters, below, safeR_of_safeB v⟩, fun q => by
    simpa [Outcome.below, FairRefineStatementV11.Outcome.settles] using open_ q⟩

/-! ## Every property and every request is accounted for -/

/-- The properties and the requests are those of the source, all of them and in its order, and no two of either kind
have the same place. -/
theorem claim_listed {g m scope ks ps rs r pending out plan filters}
    (d : Describes g m scope ks ps rs r pending out plan filters) :
    ∃ qs os, queries plan = .ok qs ∧ requests g m = .ok os ∧ r.asked.map (·.1) = qs.map (·.at_) ∧
      r.owed.map (·.1) = os.map (·.at_) ∧ rs.map (·.1) = os.map (·.at_) ∧ (∀ q ∈ pending, q ∈ os) ∧
      (r.asked.map (·.1)).Nodup ∧ (r.owed.map (·.1)).Nodup := by
  obtain ⟨older, open_, below⟩ := describes_below d
  obtain ⟨os, read', _, places, sub⟩ := RefineStatementV11.claim_requests below
  obtain ⟨b, all, rfl⟩ := d.behaviors
  obtain ⟨read, same, _⟩ := behaviors_fits d.prepared all
  cases read'.symm.trans same
  have one : (listsOf b).asked.map (·.1) = (b.answers.map (·.query)).map (·.at_) := by
    simp [listsOf, Answer.brief, Function.comp_def]
  have two : (listsOf b).owed.map (·.1) = (b.dues.map (·.request)).map (·.at_) := by
    simp [listsOf, Due.brief, Function.comp_def]
  exact ⟨_, _, read, read', one, two, places, fun q hq => sub.subset ((open_ q).mp hq).1,
    one ▸ queries_distinct read, two ▸ requests_distinct d.prepared read'⟩

/-- A property is in a setting that the state semantics leaves out. -/
theorem property_uncovered {g m scope ks ps rs r pending out plan filters}
    (d : Describes g m scope ks ps rs r pending out plan filters) :
    ∀ a ∈ r.asked, ("properties", a.1.position) ∈ uncovered plan := by
  obtain ⟨qs, _, read, _, places, _⟩ := claim_listed d
  intro a ha
  have mem : a.1 ∈ qs.map (·.at_) := places ▸ List.mem_map.mpr ⟨a, ha, rfl⟩
  rcases queries_ok read with ⟨rfl, _⟩ | ⟨i, es, s, set, _, at_⟩
  · simp at mem
  · rw [at_] at mem
    obtain ⟨k, _, e⟩ := List.mem_map.mp mem
    exact e ▸ TemporalStatementV11.excluded_uncovered set (by decide)

theorem mem_retained {g m scope ks ps rs r pending out plan filters} {x : Setting}
    (d : Describes g m scope ks ps rs r pending out plan filters) (new : out.old = false) :
    x ∈ scope.omitted ↔ x ∈ RefineStatementV11.retained plan rs pending ∧ covers r pending out x = false := by
  have om := d.omissions
  cases out with
  | older => cases new
  | _ => rw [show scope.omitted = _ from om, retained, List.mem_filter]; simp

/-- **`properties` is an omission exactly as long as one of its entries is open.** -/
theorem properties_retained {g m scope ks ps rs r pending out plan filters}
    (d : Describes g m scope ks ps rs r pending out plan filters) (new : out.old = false) {a} (ha : a ∈ r.asked) :
    ("properties", a.1.position) ∈ scope.omitted ↔ ∃ k ∈ unproved out r.asked, k.position = a.1.position := by
  rw [mem_retained d new]
  have here : r.asked.any (·.1.position == a.1.position) = true := List.any_eq_true.mpr ⟨a, ha, by simp⟩
  simp only [TemporalStatementV11.retained_other (rs := rs) (pending := pending) (property_uncovered d a ha) (by simp),
    true_and, covers, here]
  simp

/-- **A `refines` setting is one exactly as long as one of its requests is open.** -/
theorem refines_retained {g m scope ks ps rs r pending out plan filters}
    (d : Describes g m scope ks ps rs r pending out plan filters) (new : out.old = false) {s} (hs : s ∈ rs) :
    settingFor s.1 ∈ scope.omitted ↔ ∃ q ∈ pending, q.at_.position = s.1.position := by
  obtain ⟨_, _, below⟩ := describes_below d
  have asked' : rs.any (fun t => settingFor t.1 = settingFor s.1) = true := List.any_eq_true.mpr ⟨s, hs, by simp⟩
  rw [mem_retained d new, RefineStatementV11.retained, List.mem_filter]
  simp only [RefineStatementV11.setting_uncovered below s hs, asked', Bool.not_true, Bool.false_or, true_and]
  simp [settingFor, covers]

/-- **`fairness` is one as long as a property or a request is open**, if the outcome is not about the fair behaviors,
and if a clause of the model has no instance, whatever holds without it. -/
theorem fairness_retained {g m scope ks ps rs r pending out plan filters i}
    (d : Describes g m scope ks ps rs r pending out plan filters) (new : out.old = false)
    (set : ("fairness", i) ∈ uncovered plan) :
    ("fairness", i) ∈ scope.omitted ↔
      out.fairly = false ∨ unproved out r.asked ≠ [] ∨ pending ≠ [] ∨ r.vacant ≠ [] := by
  rw [mem_retained d new]
  simp only [TemporalStatementV11.retained_other (rs := rs) (pending := pending) set (by simp), true_and, covers]
  cases pending <;> cases unproved out r.asked <;> cases out.fairly <;> cases r.vacant <;> simp

/-- **Every other setting stays**, as in the older claims: `expect` is one of them. -/
theorem others_retained {g m scope ks ps rs r pending out plan filters} {x : Setting}
    (d : Describes g m scope ks ps rs r pending out plan filters) (new : out.old = false) (set : x ∈ uncovered plan)
    (p : x.1 ≠ "properties") (f : x.1 ≠ "fairness") (n : x.1 ≠ "refines") : x ∈ scope.omitted :=
  (mem_retained d new).mpr ⟨TemporalStatementV11.retained_other set n, by simp [covers, p, f]⟩

/-! ## What the claims say of each other -/

/-- The scope and every list are functions of the source and the outcome. -/
theorem claim_fixed {g m scope scope' ks ks' ps ps' rs rs' r r' pending pending' out}
    (a : Claim g m scope ks ps rs r pending out) (b : Claim g m scope' ks' ps' rs' r' pending' out) :
    scope = scope' ∧ ks = ks' ∧ ps = ps' ∧ rs = rs' ∧ r = r' ∧ pending = pending' := by
  obtain ⟨p, gs, d, _⟩ := a
  obtain ⟨q, hs, e, _⟩ := b
  cases d.prepared.symm.trans e.prepared
  obtain ⟨xs, all, rfl, rfl⟩ := d.refines
  obtain ⟨ys, all', rfl, rfl⟩ := e.refines
  cases all.symm.trans all'
  obtain ⟨_, has, rfl⟩ := d.behaviors
  obtain ⟨_, has', rfl⟩ := e.behaviors
  cases has.symm.trans has'
  refine ⟨?_, d.slots.trans e.slots.symm, Except.ok.inj (d.steps.symm.trans e.steps), rfl, rfl, rfl⟩
  have same : scope.omitted = scope'.omitted := by
    have one := d.omissions
    have two := e.omissions
    cases out with
    | older =>
      obtain ⟨_, _, _, _, a, b, om⟩ := one
      obtain ⟨_, _, _, _, a', b', om'⟩ := two
      cases a.symm.trans a'
      cases b.symm.trans b'
      exact om.trans om'.symm
    | _ => exact Eq.trans one (Eq.symm two)
  cases scope <;> cases scope' <;> simp_all [Scope.omitted]

/-- **Never both.** A property that a claim says holds fails in no other claim, under any description. -/
theorem claim_exclusive {g m scope scope' ks ks' ps ps' rs rs' r r' pending pending' hs is k l}
    (a : Claim g m scope ks ps rs r pending (.holds hs is)) (mem : k ∈ hs) :
    ¬ Claim g m scope' ks' ps' rs' r' pending' (.refuted k l) := by
  obtain ⟨_, _, _, s⟩ := a
  rintro ⟨_, _, _, v⟩
  exact exclusiveB s mem v

/-- Nor does another claim break a clause of a request that holds. -/
theorem claim_exclusive_broken {g m scope scope' ks ks' ps ps' rs rs' r r' pending pending' hs is k i l}
    (a : Claim g m scope ks ps rs r pending (.holds hs is)) (mem : k ∈ is) :
    ¬ Claim g m scope' ks' ps' rs' r' pending' (.broken k i l) := by
  obtain ⟨_, _, _, s⟩ := a
  rintro ⟨_, _, _, v⟩
  exact exclusiveB_goal s mem v

/-- Nor does a start or a step of it fail. -/
theorem claim_exclusive_unsafe {g m scope scope' ks ks' ps ps' rs rs' r r' pending pending' hs is tr f}
    (a : Claim g m scope ks ps rs r pending (.holds hs is))
    (b : Claim g m scope' ks' ps' rs' r' pending' (.violation tr f)) : f.at_ ∉ is := by
  obtain ⟨_, _, _, s⟩ := a
  obtain ⟨_, _, _, v⟩ := b
  exact (exclusiveB_steps s v).1

/-- The older failures of a state, a step or a plain request are excluded as before. -/
theorem claim_exclusive_states {g m scope scope' ks ks' ps ps' rs rs' r r' pending pending' hs is o}
    (a : Claim g m scope ks ps rs r pending (.holds hs is))
    (b : Claim g m scope' ks' ps' rs' r' pending' (.older (.older (.states o)))) : o = .safe := by
  obtain ⟨_, _, below, _⟩ := claim_below a
  obtain ⟨⟨_, _, older⟩, _⟩ := claim_older.mp b
  exact RefineStatementV11.claim_exclusive below
    (TemporalStatementV11.claim_states.mp (FairRefineStatementV11.claim_older.mp older).1).1

/-- What is judged is selected in the lists of the claim, a request with all instances of its spec and no clause
without one. -/
theorem judged_selected {g m scope ks ps rs r pending out plan filters c}
    (d : Describes g m scope ks ps rs r pending out plan filters) (read : readB g m = .ok c) :
    (∀ j ∈ c.judged, (j.at_, .selected j.form.parts) ∈ r.asked) ∧
      (∀ f ∈ c.goals, (f.refined.at_, .selected f.goals.instances) ∈ r.owed ∧ f.goals.vacant = []) ∧
      r.model = c.model.expansion.instances ∧ r.vacant = c.model.expansion.vacant ∧ r.views = c.model.views := by
  obtain ⟨_, b, all, model, asks, _, owes, _⟩ := readB_parts read
  obtain ⟨_, all', rfl⟩ := d.behaviors
  cases all.symm.trans all'
  obtain ⟨_, _, _, _, _, _, _, _, _, props, goals⟩ := attachedB d.prepared read
  refine ⟨fun j hj => ?_, fun f hf => ?_, by simp [listsOf, model], by simp [listsOf, model], by simp [listsOf, model]⟩
  · obtain ⟨q, _, mem, _, _, _, _, runs⟩ := props j hj
    rw [runs.place]
    rw [asks] at mem
    exact mem
  · obtain ⟨q, _, mem, full, _, _, _, _, runs⟩ := goals f hf
    rw [runs.place]
    rw [owes] at mem
    exact ⟨mem, full⟩

/-- A claim that something holds names properties and requests of the source that are judged. -/
theorem claim_holds {g m scope ks ps rs r pending hs is} (h : Claim g m scope ks ps rs r pending (.holds hs is)) :
    (∀ k ∈ hs, ∃ parts, (k, .selected parts) ∈ r.asked) ∧ ∀ k ∈ is, ∃ goals, (k, .selected goals) ∈ r.owed := by
  obtain ⟨_, _, d, c, bound, _, props, goals⟩ := h
  obtain ⟨one, two, _⟩ := judged_selected d bound.1
  constructor
  · intro k hk
    obtain ⟨j, hj, rfl, _⟩ := props k hk
    exact ⟨_, one j hj⟩
  · intro k hk
    obtain ⟨f, hf, rfl, _⟩ := goals k hk
    exact ⟨_, (two f hf).1⟩

/-- So does one that a property fails. -/
theorem claim_refuted {g m scope ks ps rs r pending k l} (h : Claim g m scope ks ps rs r pending (.refuted k l)) :
    ∃ parts, (k, .selected parts) ∈ r.asked := by
  obtain ⟨_, _, d, c, bound, _, j, hj, rfl, _⟩ := h
  exact ⟨_, (judged_selected d bound.1).1 j hj⟩

/-- And one that a clause is broken, whose instance is one of those listed. -/
theorem claim_broken {g m scope ks ps rs r pending k i l} (h : Claim g m scope ks ps rs r pending (.broken k i l)) :
    ∃ goals, (k, .selected goals) ∈ r.owed ∧ i < goals.length := by
  obtain ⟨_, _, d, c, bound, _, f, hf, rfl, _, x, clause, _⟩ := h
  refine ⟨_, ((judged_selected d bound.1).2.1 f hf).1, ?_⟩
  have := (List.getElem?_eq_some_iff.mp clause).1
  simpa [Expansion.fairness, clausesFrom_length] using this

/-- A property that fails leaves open every other one, and every request. -/
theorem open_refuted {g m scope ks ps rs r pending k l plan filters}
    (d : Describes g m scope ks ps rs r pending (.refuted k l) plan filters) :
    (∀ a ∈ r.asked, a.1 ≠ k → a.1 ∈ unproved (.refuted k l) r.asked) ∧ requests g m = .ok pending := by
  refine ⟨fun a ha no => TemporalStatementV11.mem_leaves.mpr ⟨⟨a.2, ha⟩, by
    simpa [Outcome.below, FairRefineStatementV11.Outcome.below, TemporalStatementV11.Outcome.decides] using no⟩, ?_⟩
  obtain ⟨xs, all, _, rfl⟩ := d.refines
  rw [show FairRefineStatementV11.leaves (Outcome.refuted k l).below _ = _ from FairRefineStatementV11.leaves_older]
  rw [(placed_fits d.prepared all).1]
  exact congrArg _ (by
    rw [RefineStatementV11.leaves_all (fun _ _ => rfl), List.map_map]
    rfl)

/-- **Full.** A claim that omits nothing has decided every property and leaves no request open. If the model sets a
fairness, the claim is about its fair behaviors, and every clause has an instance. -/
theorem recover_full {g m ks ps rs r pending out} (new : out.old = false)
    (h : Claim g m .Full ks ps rs r pending out) : unproved out r.asked = [] ∧ pending = [] ∧
      ∀ plan filters i, prepare g m = .ok (plan, filters) → ("fairness", i) ∈ uncovered plan →
        out.fairly = true ∧ r.vacant = [] := by
  obtain ⟨plan, filters, d, _⟩ := h
  have none : unproved out r.asked = [] := by
    refine List.eq_nil_iff_forall_not_mem.mpr fun k hk => ?_
    obtain ⟨⟨a, ha⟩, _⟩ := TemporalStatementV11.mem_leaves.mp hk
    have := (properties_retained d new ha).mpr ⟨k, hk, rfl⟩
    simp [Scope.omitted] at this
  have closed : pending = [] := by
    refine List.eq_nil_iff_forall_not_mem.mpr fun q hq => ?_
    obtain ⟨_, open_, below⟩ := describes_below d
    obtain ⟨s, hs, place⟩ := RefineStatementV11.pending_requested below q ((open_ q).mp hq).1
    have := (refines_retained d new hs).mpr ⟨q, hq, by rw [place]⟩
    simp [Scope.omitted] at this
  refine ⟨none, closed, fun plan' filters' i p set => ?_⟩
  cases d.prepared.symm.trans p
  have kept := fun h => (by simpa [Scope.omitted] using (fairness_retained d new set).mpr h : False)
  exact ⟨Bool.not_eq_false _ |>.mp fun no => kept (.inl no),
    Classical.not_not.mp fun no => kept (.inr (.inr (.inr no)))⟩

/-- **A claim that omits nothing and says what holds has all of it:** every property of the source, and every request,
one without fairness by the older route and a fair one here. -/
theorem full_holds {g m ks ps rs r pending hs is} (h : Claim g m .Full ks ps rs r pending (.holds hs is)) :
    (∀ a ∈ r.asked, a.1 ∈ hs) ∧ ∀ s ∈ rs, s.2 = .selected ∨ s.1 ∈ is := by
  obtain ⟨props, none, _⟩ := recover_full rfl h
  obtain ⟨plan, filters, d, _⟩ := h
  constructor
  · intro a ha
    refine Decidable.byContradiction fun no => ?_
    have : a.1 ∈ unproved (.holds hs is) r.asked := TemporalStatementV11.mem_leaves.mpr ⟨⟨a.2, ha⟩, by
      simpa [Outcome.below, FairRefineStatementV11.Outcome.below, TemporalStatementV11.Outcome.decides] using no⟩
    simp [props] at this
  · obtain ⟨_, open_, below⟩ := describes_below d
    rintro ⟨k, s⟩ hr
    refine Decidable.byContradiction fun no => ?_
    rw [not_or] at no
    obtain ⟨q, hq, rfl⟩ := (RefineStatementV11.open_safe below k).mpr ⟨s, hr, no.1⟩
    have := (open_ q).mpr ⟨hq, by simpa [Outcome.below, FairRefineStatementV11.Outcome.settles] using no.2⟩
    simp [none] at this

/-! ## Claims from proofs -/

/-- The requests that a claim leaves open. -/
def pendingOf (g : Graph) (m : String) (out : Outcome) : List Request := FairRefineStatementV11.pendingOf g m out.below

/-- What the source must be asked before a proof is a claim with a new outcome. The kernel evaluates it. An older
outcome has the claim of its own statement (`claim_older`). -/
def describes (g : Graph) (m : String) (scope : Scope) (constraints : List Setting) (steps : Option Listing)
    (requests : List (Occurrence × Standing)) (lists : Lists) (coverage : F0.Canonical.Coverage) (out : Outcome) :
    Bool :=
  !out.old && match prepare g m, placed g m .finite, behaviors g m with
  | .ok (plan, fs), .ok xs, .ok b =>
    decide (requests = xs.map (Obligation.brief ·.1)) && decide (lists = listsOf b) &&
      decide (scope.omitted =
        retained plan requests (FairRefineStatementV11.leaves out.below (xs.map (·.1))) lists out) &&
      decide (constraints = slots fs) && decide (coverageOf plan = coverage) &&
      match listing plan m with | .ok l => decide (l = steps) | .error _ => false
  | _, _, _ => false

theorem claim {g m scope constraints steps requests lists coverage out}
    (d : describes g m scope constraints steps requests lists coverage out = true) (v : Verdict g m coverage out) :
    Claim g m scope constraints steps requests lists (pendingOf g m out) out := by
  unfold describes at d
  rw [Bool.and_eq_true] at d
  obtain ⟨new, d⟩ := d
  split at d
  · rename_i plan fs xs b p all has
    simp only [Bool.and_eq_true, decide_eq_true_eq] at d
    obtain ⟨⟨⟨⟨⟨req, read⟩, om⟩, ks⟩, cov⟩, l⟩ := d
    split at l
    · rename_i l' e
      have open_ : pendingOf g m out = FairRefineStatementV11.leaves out.below (xs.map (·.1)) := by
        simp only [pendingOf, FairRefineStatementV11.pendingOf, all]
      refine ⟨plan, fs, ⟨p, prepare_source p, ⟨xs, all, req, open_⟩, ⟨b, has, read⟩, ?_, ks,
        of_decide_eq_true l ▸ e, StepStatementV11.prepare_reads p⟩, cov ▸ v⟩
      rw [open_]
      cases out with
      | older => cases new
      | _ => exact om
    · cases l
  · cases d

end BehaviorStatementV11
