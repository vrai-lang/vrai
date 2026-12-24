import V11FairRefine
import V11TemporalCert

/-!
# Certificates for fair refinements

The kernel checks two things about a request whose spec states a fairness:

- that a lasso is a fair behavior of the model that, seen through the map, does not keep a clause of the spec
  (`refutes`). The loop is looked at with the step that closes it;
- that every fair behavior keeps every clause (`FairProof`). A behavior that does not would stay forever, from some
  point on, on steps that do not take the action. `Empty` shows for each clause that no run on such steps keeps
  the fairness of the model.

The certificate has for each state its image, its steps and what the fairness of the model gives there, and for
each image what the fairness of the spec gives. So the kernel evaluates each action once at each state.

The starts and the steps of the request are checked by `V11RefineCert`, and the fair behavior that goes on from
every state by `V11TemporalCert`. Nothing that a search proposes is trusted, and no statement depends on this file.
-/

namespace F0.V11
open F0.Canonical (Coverage)
open Surface (Graph)
open SourceSem (Res)

/-! ## A lasso that breaks a clause -/

/-- The loop does not keep the clause: no step of it takes the action, not the one that closes it either, and
the action is enabled everywhere on it, or for a strong clause somewhere. -/
def Fairness.broken (f : Fairness) (l : Loop V) (k : Clause) : Bool :=
  (match k.strong with
    | false => l.cycle.all fun v => !f.idle k v
    | true => l.cycle.any fun v => !f.idle k v) &&
  l.steps.cycle.all fun e => !f.took k e.1 e.2

theorem Fairness.broken_sound {f : Fairness} {l k} (h : f.broken l k = true) : ¬ f.Keeps l.run k := by
  unfold Fairness.broken at h
  rw [Bool.and_eq_true] at h
  obtain ⟨on, never⟩ := h
  rintro (idle | took)
  · cases s : k.strong <;> simp only [s] at on idle
    · obtain ⟨m, le, d⟩ := idle l.stem.length
      have := List.all_eq_true.mp on _ (l.run_late le)
      simp [Fairness.idle_iff.mpr d] at this
    · obtain ⟨x, hx, yes⟩ := List.any_eq_true.mp on
      obtain ⟨n, all⟩ := idle
      obtain ⟨m, le, e⟩ := l.run_often hx n
      have := all m le
      rw [e] at this
      simp [Fairness.idle_iff.mpr this] at yes
  · obtain ⟨m, le, t⟩ := took l.stem.length
    have late : l.steps.run m ∈ l.steps.cycle := l.steps.run_late (by simpa [Loop.steps, links_length] using le)
    have := List.all_eq_true.mp never _ late
    rw [Loop.run_steps] at this
    simp [Fairness.took_iff.mpr t] at this

def Fairness.answered (f : Fairness) (v : V) : Bool := f.clauses.all fun k => isOk (f.changes k v)

theorem Fairness.answered_iff {f : Fairness} {v} : f.answered v = true ↔ f.Answers v := by
  simp only [Fairness.answered, List.all_eq_true, isOk_iff, Fairness.Answers]

/-- The image of a state. `sees` says that there is one. -/
def Refined.seen (r : Refined) (v : V) : V := match r.imageOf v with | .ok a => a | _ => v

def Refined.sees (r : Refined) (v : V) : Bool := isOk (r.imageOf v)

theorem Refined.seen_of {r : Refined} {v} (h : r.sees v = true) : r.imageOf v = .ok (r.seen v) := by
  obtain ⟨a, e⟩ := isOk_iff.mp h
  simp only [Refined.seen, e]

/-- The model with every judged request, as `V11TemporalCert` checks one. -/
def FairContext.strict (c : FairContext) : TemporalContext := ⟨c.whole, c.model.fairness, [], []⟩

/-- Is the lasso a fair behavior of the model that breaks the clause of the spec, and nothing else? -/
def FairContext.refutes (c : FairContext) (f : FairRefined) (k : Clause) (l : Loop V) : Bool :=
  mem (l.run 0) c.program.starts && l.states.all (legal.good' c.program) &&
    (match c.whole.opens (l.run 0) with | .ok none => true | _ => false) &&
    (l.steps.states.all fun e => c.strict.still e.1 e.2) && l.states.all c.model.fairness.answered &&
    c.temporal.fairly l && l.states.all f.refined.sees &&
    (l.states.all fun v => f.goals.fairness.answered (f.refined.seen v)) &&
    f.goals.fairness.broken (l.map f.refined.seen) k

theorem FairContext.refutes_sound {c : FairContext} {f k l} (h : c.refutes f k l = true) :
    c.Refutes f k l.run := by
  simp only [FairContext.refutes, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨start, clean⟩, opens⟩, quiet⟩, answers⟩, fair⟩, sees⟩, goals⟩, broken⟩ := h
  obtain ⟨runs, fair⟩ := TemporalContext.fairly_sound fair
  have quiet : ∀ n, c.strict.still (l.run n) (l.run (n + 1)) = true := fun n => by
    have := quiet _ (l.steps.run_mem n)
    rwa [Loop.run_steps] at this
  refine ⟨⟨mem_iff.mp start, runs⟩, fun n => good_diagnostic (clean _ (l.run_mem n)), ?_, fun n => ?_, fun n => ?_,
    fun n => Fairness.answered_iff.mp (answers _ (l.run_mem n)), fair, (l.map f.refined.seen).run, fun n => ?_,
    fun n => ?_, Fairness.broken_sound broken⟩
  · split at opens
    · assumption
    · cases opens
  · have := quiet n
    simp only [TemporalContext.still, Bool.and_eq_true] at this
    exact StepContext.keeps_iff.mp this.1
  · have := quiet n
    simp only [TemporalContext.still, Bool.and_eq_true] at this
    have k := this.2
    split at k
    · assumption
    · cases k
  · rw [Loop.run_map]
    exact Refined.seen_of (sees _ (l.run_mem n))
  · rw [Loop.run_map]
    exact Fairness.answered_iff.mp (goals _ (l.run_mem n))

/-- The judged fair request at a place. -/
def FairContext.at_ (c : FairContext) (k : Occurrence) : Option FairRefined :=
  c.judged.find? fun f => decide (f.refined.at_ = k)

theorem FairContext.at_some {c : FairContext} {k f} (h : c.at_ k = some f) : f ∈ c.judged ∧ f.refined.at_ = k :=
  ⟨List.mem_of_find?_eq_some h, by simpa using List.find?_some h⟩

def brokenF (c : FairContext) (k : Occurrence) (i : Nat) (l : Loop V) : Bool :=
  match c.at_ k with
  | none => false
  | some f => match f.goals.fairness.clauses[i]? with
    | none => false
    | some x => c.refutes f x l

theorem violationF {g m scope c k i l} (bound : BoundF g m scope c) (h : brokenF c k i l = true) :
    ViolationF g m scope k i l := by
  unfold brokenF at h
  split at h
  · cases h
  rename_i f e
  split at h
  · cases h
  rename_i x clause
  obtain ⟨mem, place⟩ := FairContext.at_some e
  exact ⟨c, bound, f, mem, place, x, clause, FairContext.refutes_sound h⟩

theorem unsafeF {g m scope c tr f} (bound : BoundF g m scope c) (h : brokenR c.whole tr f = true) :
    UnsafeF g m scope tr f := ⟨c, bound, brokenR_sound h⟩

/-! ## What the certificate says of a state -/

structure Station where
  /-- Its number in the graph of each clause of the spec. -/
  nums : List Nat
  image : V
  next : List V
  /-- The other states that each clause of the model gives from it. -/
  taken : List (List V)
  deriving Inhabited

structure FairProof where
  ways : Map Way
  stations : Map Station
  /-- The other states of the spec that each clause of the spec gives from an image. -/
  images : Map (List (List V))
  /-- For each clause of the spec the steps that do not keep it, and why no fair run stays on them. -/
  graphs : List (List Arc × Empty)

def alike : List V → List V → Bool
  | [], [] => true
  | v :: vs, w :: ws => v.same w && alike vs ws
  | _, _ => false

theorem alike_eq : ∀ {vs ws}, alike vs ws = true → vs = ws
  | [], [], _ => rfl
  | v :: vs, w :: ws, h => by
    simp only [alike, Bool.and_eq_true] at h
    rw [same_iff.mp h.1, alike_eq h.2]

/-- Each clause gives from `v` what the list says. -/
def Fairness.gives (f : Fairness) (v : V) : List Clause → List (List V) → Bool
  | [], [] => true
  | k :: ks, ws :: rest => (match f.changes k v with | .ok us => alike us ws | _ => false) && f.gives v ks rest
  | _, _ => false

theorem Fairness.gives_at {f : Fairness} {v} : ∀ {ks : List Clause} {wss : List (List V)}, f.gives v ks wss = true →
    ∀ {i : Nat} {k}, ks[i]? = some k →
    ∃ ws, wss[i]? = some ws ∧ f.changes k v = .ok ws
  | k :: ks, ws :: rest, h, i, j, at_ => by
    simp only [Fairness.gives, Bool.and_eq_true] at h
    cases i with
    | zero =>
      cases at_
      have one := h.1
      split at one
      · rename_i us e
        exact ⟨ws, rfl, alike_eq one ▸ e⟩
      · cases one
    | succ i => exact gives_at h.2 at_

theorem Fairness.gives_answers {f : Fairness} {v wss} (h : f.gives v f.clauses wss = true) : f.Answers v := by
  intro k hk
  obtain ⟨i, at_⟩ := List.getElem?_of_mem hk
  obtain ⟨ws, _, e⟩ := Fairness.gives_at h at_
  exact ⟨ws, e⟩

/-- `fairMarks`, from what the clauses give. -/
def marksOf (w : V) : Nat → List Clause → List (List V) → List Nat
  | n, k :: ks, ws :: rest => (match k.strong with
      | false => if ws.isEmpty || mem w ws then [n] else []
      | true => (if ws.isEmpty then [n] else []) ++ if mem w ws then [n + 1] else []) ++
    marksOf w (n + 2) ks rest
  | _, _, _ => []

theorem marksOf_eq {f : Fairness} {v w} : ∀ {ks wss n}, f.gives v ks wss = true →
    marksOf w n ks wss = fairMarks f v w n ks
  | [], [], _, _ => rfl
  | k :: ks, ws :: rest, n, h => by
    simp only [Fairness.gives, Bool.and_eq_true] at h
    have one := h.1
    split at one
    · rename_i us e
      cases alike_eq one
      have idle : f.idle k v = ws.isEmpty := by
        unfold Fairness.idle
        rw [e]
        cases ws <;> rfl
      have took : f.took k v w = mem w ws := by
        unfold Fairness.took
        rw [e]
      rw [marksOf, fairMarks, marksOf_eq h.2, idle, took]
      cases k.strong <;> rfl
    · cases one

def stationOk (c : FairContext) (f : FairRefined) (x : V × Station) : Bool :=
  (match f.refined.imageOf x.1 with | .ok a => a.same x.2.image | _ => false) &&
    alike (legal.steps c.program x.1) x.2.next && c.model.fairness.gives x.1 c.model.fairness.clauses x.2.taken

def imageOk (f : FairRefined) (x : V × List (List V)) : Bool :=
  f.goals.fairness.gives x.1 f.goals.fairness.clauses x.2

theorem stationOk_image {c f x} (h : stationOk c f x = true) : f.refined.imageOf x.1 = .ok x.2.image := by
  simp only [stationOk, Bool.and_eq_true] at h
  have := h.1.1
  split at this
  · rename_i a e
    rw [e, same_iff.mp this]
  · cases this

/-! ## The steps that do not keep a clause -/

/-- The mark of an enabled action of the spec comes after those of the model's fairness. -/
def enabledMark (c : FairContext) : Nat := 2 * c.model.fairness.clauses.length

/-- The step from `v` to `w` in the graph of clause `j`. There is none if the step takes the action, nor for a weak
clause if the action is not enabled. A state or an image that is missing gives nothing. -/
def FairProof.arcTo (c : FairContext) (p : FairProof) (j : Nat) (strong : Bool) (s : Station) (w : V) :
    Option (List Arc) :=
  match p.stations.find w, p.images.find s.image with
  | some t, some wss => match wss[j]?, s.nums[j]?, t.nums[j]? with
    | some ws, some a, some b =>
      if mem t.image ws || (!strong && ws.isEmpty) then some [] else
      some [⟨a, b, marksOf w 0 c.model.fairness.clauses s.taken ++ if ws.isEmpty then [] else [enabledMark c]⟩]
    | _, _, _ => none
  | _, _ => none

def FairProof.arcs (c : FairContext) (p : FairProof) (j : Nat) (strong : Bool) : Option (List Arc) :=
  joined (p.stations.toList.flatMap fun x => (x.1 :: x.2.next).map (p.arcTo c j strong x.2))

def condsOf (c : FairContext) (strong : Bool) : List Cond :=
  fairConds 0 c.model.fairness.clauses ++ if strong then [.often (enabledMark c)] else []

/-- A run that does not keep a clause is, from some point on, on steps that do not. -/
theorem Fairness.not_keeps {f : Fairness} {τ k} (h : ¬ f.Keeps τ k) :
    (∃ n, ∀ m, n ≤ m → ¬ f.Takes k (τ m) (τ (m + 1)) ∧ (k.strong = false → ¬ f.Disabled k (τ m))) ∧
      (k.strong = true → ∀ n, ∃ m, n ≤ m ∧ ¬ f.Disabled k (τ m)) := by
  unfold Fairness.Keeps at h
  rw [not_or] at h
  obtain ⟨off, never⟩ := h
  simp only [Classical.not_forall, not_exists, not_and] at never
  obtain ⟨n, never⟩ := never
  cases s : k.strong <;> simp only [s] at off
  · simp only [Classical.not_forall, not_exists, not_and] at off
    obtain ⟨n', off⟩ := off
    exact ⟨⟨max n n', fun m le => ⟨never m (by omega), fun _ => off m (by omega)⟩⟩, nofun⟩
  · refine ⟨⟨n, fun m le => ⟨never m le, nofun⟩⟩, fun _ a => ?_⟩
    simp only [not_exists, Classical.not_forall] at off
    obtain ⟨m, le, no⟩ := off a
    exact ⟨m, le, no⟩

/-- **Every fair behavior keeps the clause.** -/
theorem keeps_of {c : FairContext} {f : FairRefined} {p : FairProof} {j k es e} {σ τ : Nat → V}
    (stations : ∀ x ∈ p.stations.toList, stationOk c f x = true)
    (images : ∀ x ∈ p.images.toList, imageOk f x = true) (clause : f.goals.fairness.clauses[j]? = some k)
    (arcs : p.arcs c j k.strong = some es) (dead : Empty.check (condsOf c k.strong) e es = true)
    (here : ∀ n, (p.stations.find (σ n)).isSome = true) (runs : c.program.Runs σ)
    (fair : c.model.fairness.Fair σ) (follows : f.refined.Follows σ τ) : f.goals.fairness.Keeps τ k := by
  refine Classical.byContradiction fun no => ?_
  obtain ⟨⟨N, bad⟩, on⟩ := Fairness.not_keeps no
  have at_ : ∀ n, ∃ s, p.stations.find (σ n) = some s := fun n => Option.isSome_iff_exists.mp (here n)
  let s : Nat → Station := fun n => (at_ n).choose
  have found : ∀ n, p.stations.find (σ n) = some (s n) := fun n => (at_ n).choose_spec
  have good : ∀ n, stationOk c f (σ n, s n) = true := fun n => stations _ (Map.mem_of_find (found n))
  have image : ∀ n, τ n = (s n).image := fun n => Res.ok.inj ((follows n).symm.trans (stationOk_image (good n)))
  have gives : ∀ n, c.model.fairness.gives (σ n) c.model.fairness.clauses (s n).taken = true := fun n => by
    have := good n
    simp only [stationOk, Bool.and_eq_true] at this
    exact this.2
  -- What the spec gives from each image.
  let ws : Nat → List V := fun n => (((p.images.find (s n).image).getD [])[j]?).getD []
  let arc : Nat → Arc := fun n => ⟨((s n).nums[j]?).getD 0, ((s (n + 1)).nums[j]?).getD 0,
    marksOf (σ (n + 1)) 0 c.model.fairness.clauses (s n).taken ++ if (ws n).isEmpty then [] else [enabledMark c]⟩
  have step : ∀ n, f.goals.fairness.changes k (τ n) = .ok (ws n) ∧
      (mem (τ (n + 1)) (ws n) = false → (k.strong = false → (ws n).isEmpty = false) → arc n ∈ es) := by
    intro n
    have next : σ (n + 1) ∈ σ n :: (s n).next := by
      have := good n
      simp only [stationOk, Bool.and_eq_true] at this
      rw [← alike_eq this.1.2]
      rcases runs n with stays | goes
      · exact stays ▸ List.mem_cons_self
      · exact List.mem_cons_of_mem _ (mem_steps_iff.mpr goes)
    obtain ⟨ys, one, sub⟩ := joined_mem arcs (List.mem_flatMap.mpr ⟨_, Map.mem_of_find (found n),
      List.mem_map.mpr ⟨_, next, rfl⟩⟩)
    unfold FairProof.arcTo at one
    rw [found (n + 1)] at one
    dsimp only at one
    split at one <;> try cases one
    rename_i t wss there look
    cases there
    split at one <;> try cases one
    rename_i us a b gave from_ to
    obtain ⟨us', gave', changes⟩ := Fairness.gives_at (images _ (Map.mem_of_find look)) clause
    cases gave.symm.trans gave'
    have same : ws n = us := by simp only [ws, look, Option.getD_some, gave]
    refine ⟨by rw [image, same]; exact changes, fun out weak => ?_⟩
    rw [image, same] at out
    rw [same] at weak
    have stays : (mem (s (n + 1)).image us || (!k.strong && us.isEmpty)) = false := by
      rw [out, Bool.false_or]
      cases h : k.strong
      · simp [weak h]
      · rfl
    rw [stays] at one
    cases one
    refine sub _ (List.mem_singleton.mpr ?_)
    simp only [arc, same, from_, to, Option.getD_some]
  refine Empty.sound (cs := condsOf c k.strong) (e := arc) (fun n => rfl) ?_ dead N fun m le => ?_
  · intro x hx
    rcases List.mem_append.mp hx with hx | hx
    · refine fair_met (n := 0) fair (fun m y hy => List.mem_append_left _ ?_) x hx
      rw [marksOf_eq (gives m)]
      exact hy
    · split at hx
      · rename_i strong
        cases List.mem_singleton.mp hx
        intro a
        obtain ⟨m, le, d⟩ := on strong a
        refine ⟨m, le, Arc.has_of (List.mem_append_right _ ?_)⟩
        have : (ws m).isEmpty = false := by
          cases h : ws m with
          | nil => exact absurd ((step m).1.trans (by rw [h])) d
          | cons => rfl
        simp [this]
      · cases hx
  · obtain ⟨never, off⟩ := bad m le
    refine (step m).2 (Bool.not_eq_true _ |>.mp fun yes => never ⟨_, (step m).1, mem_iff.mp yes⟩) fun weak => ?_
    cases h : ws m with
    | nil => exact absurd ((step m).1.trans (by rw [h])) (off weak)
    | cons => rfl

/-! ## A fair request holds -/

/-- Every state of the set has its station, and every image what the spec gives there. -/
def FairProof.covers (p : FairProof) (all : Tree) : Bool :=
  all.every fun v => match p.stations.find v with
    | some s => (p.images.find s.image).isSome
    | none => false

/-- The graph of every clause, from clause `j` on, is the computed one, and no fair run stays on it. -/
def FairProof.dead (c : FairContext) (p : FairProof) : Nat → List Clause → List (List Arc × Empty) → Bool
  | _, [], _ => true
  | j, k :: ks, (es, e) :: rest => decide (p.arcs c j k.strong = some es) && Empty.check (condsOf c k.strong) e es &&
      p.dead c (j + 1) ks rest
  | _, _ :: _, [] => false

theorem FairProof.dead_at {c : FairContext} {p : FairProof} : ∀ {ks : List Clause} {gs i}, p.dead c i ks gs = true →
    ∀ {j : Nat} {k}, ks[j]? = some k →
      ∃ es e, p.arcs c (i + j) k.strong = some es ∧ Empty.check (condsOf c k.strong) e es = true
  | k :: ks, (es, e) :: rest, i, h, j, x, at_ => by
    simp only [FairProof.dead, Bool.and_eq_true, decide_eq_true_eq] at h
    cases j with
    | zero => cases at_; exact ⟨es, e, h.1.1, h.1.2⟩
    | succ j =>
      have := dead_at h.2 (j := j) at_
      rwa [show i + 1 + j = i + (j + 1) by omega] at this
  | _ :: _, [], _, h, _, _, _ => by cases h

/-- **A fair request holds.** `all` has every reachable state, as for the states themselves. -/
theorem holdsF_of {c : FairContext} {f all} {p : FairProof} (reached : ∀ v, Reached c.program v → all.Mem v)
    (safety : f.refined.Holds c.base.steps) (closed : closes c.temporal all p.ways = true)
    (covers : p.covers all = true) (stations : p.stations.toList.all (stationOk c f) = true)
    (images : p.images.toList.all (imageOk f) = true)
    (dead : p.dead c 0 f.goals.fairness.clauses p.graphs = true) : c.Holds f := by
  have at_ : ∀ v, Reached c.program v → ∃ s, p.stations.find v = some s ∧ (p.images.find s.image).isSome = true := by
    intro v r
    have := Tree.every_mem covers (reached v r)
    split at this
    · exact ⟨_, by assumption, this⟩
    · cases this
  have stations := List.all_eq_true.mp stations
  have images := List.all_eq_true.mp images
  refine ⟨safety, fun v r => ?_, fun v r => ?_, fun v r => closes_sound closed v (reached v r),
    fun σ b fair τ follows k hk => ?_⟩
  · obtain ⟨s, found, _⟩ := at_ v r
    have := stations _ (Map.mem_of_find found)
    simp only [stationOk, Bool.and_eq_true] at this
    exact Fairness.gives_answers this.2
  · obtain ⟨s, found, look⟩ := at_ v r
    obtain ⟨wss, look⟩ := Option.isSome_iff_exists.mp look
    exact ⟨_, stationOk_image (stations _ (Map.mem_of_find found)),
      Fairness.gives_answers (images _ (Map.mem_of_find look))⟩
  · obtain ⟨j, clause⟩ := List.getElem?_of_mem hk
    obtain ⟨es, e, arcs, none⟩ := FairProof.dead_at dead clause
    rw [Nat.zero_add] at arcs
    refine keeps_of stations images clause arcs none (fun n => ?_) b.2 fair follows
    obtain ⟨s, found, _⟩ := at_ _ (b.reached n)
    rw [found]
    rfl

/-! ## Results about the source -/

/-- `readF` by its parts, for a proof that does not evaluate a load. -/
theorem readF_of {g m r x rs} (older : readR g m .finite = .ok r) (all : rows g m = .ok (x, rs)) :
    readF g m = .ok ⟨r, x, rs.map (·.brief), rs.filterMap (·.runs), rs.filterMap (·.fair)⟩ := by
  simp only [readF, older, all]

theorem judged_all {g m scope c f} (bound : BoundF g m scope c) (hf : f ∈ c.judged) : f.refined ∈ c.all := by
  obtain ⟨⟨plan, fs⟩, p⟩ := readF_prepared bound.1 hf
  obtain ⟨_, rs, all, _, runs, judged⟩ := readF_parts bound.1
  obtain ⟨_, fits, _⟩ := rows_fits p all
  rw [judged] at hf
  obtain ⟨r, hr, fair⟩ := List.mem_filterMap.mp hf
  have := fits r hr
  unfold Row.Fits at this
  rw [fair] at this
  rw [runs]
  exact List.mem_filterMap.mpr ⟨r, hr, by simp [Row.runs, this.1, fair]⟩

theorem base_all {g m scope c r} (bound : BoundF g m scope c) (hr : r ∈ c.base.refined) : r ∈ c.all := by
  obtain ⟨base, rs, all, _, runs, _⟩ := readF_parts bound.1
  obtain ⟨_, xs, placed, _, refined⟩ := readR_parts base
  rw [refined] at hr
  obtain ⟨x, hx, e⟩ := List.mem_filterMap.mp hr
  obtain ⟨⟨plan, fs⟩, p⟩ := prepared_of_placed placed (List.ne_nil_of_mem hx)
  have plain : x.1.standing ≠ .fair := by
    have := (placed_fits p placed).2 x hx
    unfold Fits at this
    rw [e] at this
    rw [this.1]
    nofun
  have from_ : ∀ {fair : Request → Row}, r ∈ (xs.map (rowWith fair)).filterMap (·.runs) := by
    intro fair
    refine List.mem_filterMap.mpr ⟨_, List.mem_map.mpr ⟨x, hx, rfl⟩, ?_⟩
    simp only [rowWith, plain, ite_false, Row.runs, e, Option.some_or]
  rw [runs]
  unfold rows at all
  rw [placed] at all
  generalize c.model = model at all
  dsimp only at all
  repeat' first
    | contradiction
    | (cases all; exact from_)
    | split at all

/-- The starts and the steps of every judged request, fair ones too, from one check of the states. -/
theorem safety_all {g m scope c all} (bound : BoundF g m scope c) (steps : SafeS g m scope)
    (inside : ∀ v, c.base.steps.context.Within v → all.Mem v) (first : opensAll c.whole = true)
    (body : Refines c.whole all all) :
    SafeF g m scope [] ∧ ∀ f ∈ c.judged, f.refined.Holds c.base.steps := by
  have holds : ∀ r ∈ c.all, r.Holds c.base.steps := holds_tree (c := c.whole) inside first body
  exact ⟨(safeF_nil bound).mpr (safeR_of_safeS (boundR_of_boundF bound) steps fun r hr => holds r (base_all bound hr)),
    fun f hf => holds _ (judged_all bound hf)⟩

/-- Everything that a proof must pass for the request at a place, but for what is about the states and the
steps. -/
def provesF (c : FairContext) (k : Occurrence) (all : Tree) (p : FairProof) : Bool :=
  match c.at_ k with
  | none => false
  | some f => closes c.temporal all p.ways && p.covers all && p.stations.toList.all (stationOk c f) &&
      p.images.toList.all (imageOk f) && p.dead c 0 f.goals.fairness.clauses p.graphs

/-- The same from checks that are made one at a time, for a model with many states. -/
theorem provesF_of {c : FairContext} {k all p f} (here : c.at_ k = some f)
    (closed : closes c.temporal all p.ways = true) (covers : p.covers all = true)
    (stations : p.stations.toList.all (stationOk c f) = true) (images : p.images.toList.all (imageOk f) = true)
    (dead : p.dead c 0 f.goals.fairness.clauses p.graphs = true) : provesF c k all p = true := by
  simp only [provesF, here, closed, covers, stations, images, dead, Bool.and_self]

theorem provesF_sound {c : FairContext} {k all p} (reached : ∀ v, Reached c.program v → all.Mem v)
    (safety : ∀ f ∈ c.judged, f.refined.Holds c.base.steps) (h : provesF c k all p = true) :
    ∃ f ∈ c.judged, f.refined.at_ = k ∧ c.Holds f := by
  unfold provesF at h
  split at h
  · cases h
  · rename_i f e
    simp only [Bool.and_eq_true] at h
    obtain ⟨⟨⟨⟨closed, covers⟩, stations⟩, images⟩, dead⟩ := h
    obtain ⟨mem, place⟩ := FairContext.at_some e
    exact ⟨f, mem, place, holdsF_of reached (safety f mem) closed covers stations images dead⟩

/-- **Safe, and one more fair request holds.** `older` and `safety` are from `safety_all`. -/
theorem holdsF {g m scope c ks k all p} (bound : BoundF g m scope c) (older : SafeF g m scope ks)
    (safety : ∀ f ∈ c.judged, f.refined.Holds c.base.steps) (starts : c.program.starts.all all.has = true)
    (body : Clean c.program all all) (h : provesF c k all p = true) : SafeF g m scope (k :: ks) := by
  obtain ⟨d, b, safe, holds⟩ := older
  cases Except.ok.inj (bound.1.symm.trans b.1)
  refine ⟨c, bound, safe, fun i mem => ?_⟩
  rcases List.mem_cons.mp mem with rfl | mem
  · exact provesF_sound (reached_mem starts body) safety h
  · exact holds i mem

/-- The same from the start, for a model without step properties. One with constraints judges no fair request. -/
theorem closedF {g m scope c k all p} (bound : BoundF g m scope c)
    (free : c.base.steps.context.constraints = [] ∧ c.base.steps.properties = [])
    (starts : c.program.starts.all all.has = true) (body : Clean c.program all all)
    (first : opensAll c.whole = true) (refines : Refines c.whole all all) (h : provesF c k all p = true) :
    SafeF g m scope [k] := by
  have steps : SafeS g m scope := by
    refine ⟨c.base.steps, boundS_of_boundR (boundR_of_boundF bound), (StepContext.safe_nil free.2).mpr ?_⟩
    unfold Context.Safe
    rw [free.1]
    exact closed_safe starts body
  obtain ⟨older, safety⟩ := safety_all bound steps (inside starts body) first refines
  exact holdsF bound older safety starts body h

/-- One more, on the same tree of states. -/
theorem moreF {g m scope c ks k all p} (bound : BoundF g m scope c) (older : SafeF g m scope ks)
    (starts : c.program.starts.all all.has = true) (body : Clean c.program all all)
    (first : opensAll c.whole = true) (refines : Refines c.whole all all) (h : provesF c k all p = true) :
    SafeF g m scope (k :: ks) :=
  holdsF bound older (safety_all bound (safeS_of_safeR (safeR_of_safeF older)) (inside starts body) first refines).2
    starts body h

/-- No request holds in a model with a reachable state from which no fair behavior goes on. -/
theorem unclosedF {g m scope c v p xs} (bound : BoundF g m scope c) (paths : witnessed c.program xs = true)
    (mem : v ∈ xs.map (·.1)) (h : stops c.temporal v p = true) : ∀ k ks, k ∈ ks → ¬ SafeF g m scope ks := by
  rintro k ks mem' ⟨d, b, _, holds⟩
  cases Except.ok.inj (bound.1.symm.trans b.1)
  obtain ⟨f, _, _, h'⟩ := holds k mem'
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp mem
  exact FairContext.unclosed (witnessed_sound paths x hx) (stops_sound h) f h'

/-! ## Failing closed -/

/-- The source is refused, for the reason that a control expects. -/
def refusedF (g : Graph) (m : String) (why : String) : Bool :=
  match readF g m with
  | .error (.gap (.construct w _)) | .error (.gap (.frame w)) | .error (.gap (.name w))
  | .error (.admission w) => w == why
  | _ => false

/-- A model that is refused has no verdict of any kind. -/
theorem silentF {g m why} (h : refusedF g m why = true) :
    (∀ scope ks, ¬ SafeF g m scope ks) ∧ (∀ scope k i l, ¬ ViolationF g m scope k i l) ∧
      ∀ scope tr f, ¬ UnsafeF g m scope tr f := by
  have none : ∀ c, readF g m ≠ .ok c := by
    intro c e
    simp [refusedF, e] at h
  exact ⟨fun _ _ ⟨c, b, _⟩ => none c b.1, fun _ _ _ _ ⟨c, b, _⟩ => none c b.1, fun _ _ _ ⟨c, b, _⟩ => none c b.1⟩

end F0.V11
