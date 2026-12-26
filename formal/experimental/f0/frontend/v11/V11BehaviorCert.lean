import V11Behavior
import V11TemporalSplit
import V11FairRefineCert

/-!
# Certificates for properties and fair requests under one fairness

The checks are those of `V11TemporalCert` and `V11FairRefineCert`, on the two projections of one context
(`BehaviorContext.temporal` and `.fair`). Both have the same instances, so one tree of states and one set of ways
serves every property and every request of a model.

New here is what a view asks for: a failure in a model with a view needs the whole tree of states too, because a
view that has no meaning somewhere leaves no verdict (`sees`, `goalSees`). Without a view a lasso is enough.

Nothing that a search proposes is trusted, and no statement depends on this file.
-/

namespace F0.V11
open F0.Canonical (Coverage)
open Surface (Graph)

/-- `readB` by its parts, for a proof that does not evaluate a load. -/
theorem readB_ok {g m r b} (older : readR g m .finite = .ok r) (all : behaviors g m = .ok b) :
    readB g m = .ok ⟨r, b.model, b.answers.map (·.brief), b.answers.filterMap (·.judged), b.dues.map (·.brief),
      b.dues.filterMap (·.runs), b.dues.filterMap (·.goal)⟩ := by
  simp only [readB, older, all]

/-! ## Every judged request is checked for its starts and steps -/

theorem goal_all {g m c f} (h : readB g m = .ok c) (hf : f ∈ c.goals) : f.refined ∈ c.all := by
  obtain ⟨⟨plan, fs⟩, p⟩ := readB_prepared h
  obtain ⟨_, b, all, _, _, _, _, runs, goals⟩ := readB_parts h
  obtain ⟨_, _, _, fits, _⟩ := behaviors_fits p all
  obtain ⟨r, hr, fair⟩ := List.mem_filterMap.mp (goals ▸ hf)
  have := fits r hr
  unfold Due.Fits at this
  rw [fair] at this
  rw [runs]
  exact List.mem_filterMap.mpr ⟨r, hr, by simp [Due.runs, this.1, fair]⟩

theorem plain_all {g m c r} (h : readB g m = .ok c) (hr : r ∈ c.refined.refined) : r ∈ c.all := by
  obtain ⟨base, b, all, _, _, _, _, runs, _⟩ := readB_parts h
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
  have from_ : ∀ {fair : Request → Due}, r ∈ (xs.map (dueWith fair)).filterMap (·.runs) := by
    intro fair
    refine List.mem_filterMap.mpr ⟨_, List.mem_map.mpr ⟨x, hx, rfl⟩, ?_⟩
    simp only [dueWith, plain, ite_false, Due.runs, e, Option.some_or]
  rw [runs]
  unfold behaviors at all
  rw [placed] at all
  dsimp only at all
  repeat' first
    | contradiction
    | (cases all; exact from_)
    | split at all

/-- The states and the plain requests, and the starts and the steps of every fair one, from one check. -/
theorem baseB {g m scope c all} (bound : BoundB g m scope c) (steps : SafeS g m scope)
    (inside : ∀ v, c.refined.steps.context.Within v → all.Mem v) (first : opensAll c.fair.whole = true)
    (body : Refines c.fair.whole all all) :
    SafeB g m scope [] [] ∧ ∀ f ∈ c.goals, f.refined.Holds c.refined.steps := by
  have holds : ∀ r ∈ c.all, r.Holds c.refined.steps := holds_tree (c := c.fair.whole) inside first body
  exact ⟨(safeB_nil bound).mpr (safeR_of_safeS (boundR_of_boundB bound) steps fun r hr =>
      holds r (plain_all bound.1 hr)),
    fun f hf => holds _ (goal_all bound.1 hf)⟩

/-- The same for a model without step properties. One with constraints judges no property and no fair request. -/
theorem closedB {g m scope c all} (bound : BoundB g m scope c)
    (free : c.refined.steps.context.constraints = [] ∧ c.refined.steps.properties = [])
    (starts : c.program.starts.all all.has = true) (body : Clean c.program all all)
    (first : opensAll c.fair.whole = true) (refines : Refines c.fair.whole all all) :
    SafeB g m scope [] [] ∧ ∀ f ∈ c.goals, f.refined.Holds c.refined.steps := by
  refine baseB bound ⟨c.refined.steps, boundS_of_boundR (boundR_of_boundB bound), (StepContext.safe_nil free.2).mpr ?_⟩
    (inside starts body) first refines
  unfold Context.Safe
  rw [free.1]
  exact closed_safe starts body

/-! ## One more property, one more request -/

/-- **One more property holds**, by the check of `V11TemporalCert`. -/
theorem propertyB {g m scope c ps ks k all p} (bound : BoundB g m scope c) (older : SafeB g m scope ps ks)
    (starts : c.program.starts.all all.has = true) (body : Clean c.program all all)
    (h : proves c.temporal k all p = true) : SafeB g m scope (k :: ps) ks := by
  obtain ⟨d, b, safe, props, goals⟩ := older
  cases Except.ok.inj (bound.1.symm.trans b.1)
  refine ⟨c, bound, safe, fun i mem => ?_, goals⟩
  rcases List.mem_cons.mp mem with rfl | mem
  · exact proves_sound (c := c.temporal) (reached_mem starts body) h
  · exact props i mem

/-- One proof for the whole formula, or a product from each suffix for every
top-level conjunct. The latter share their fair continuations. -/
inductive BehaviorProof where
  | whole (p : Proof)
  | suffixes (ways : Map Way) (parts : List (Nodes × Empty))

/-- Match both lists exactly. In particular the proposal cannot choose the
number of instances or the predicates captured by a binder. -/
def TemporalContext.suffixChecks (c : TemporalContext) (j : JudgedT) (v : V) :
    List (Form Nat) → List (Nodes × Empty) → Bool
  | [], [] => true
  | f :: fs, (ns, p) :: ps =>
    match f.plain with
    | .always body =>
      let x := c.forFormula j body
      x.beginsAt ns body v && x.tightWith c ns p v && c.suffixChecks j v fs ps
    | _ => false
  | _, _ => false

theorem sat_suffixes {c : TemporalContext} {j : JudgedT} {fs ps σ}
    (checks : ∀ v, Reached c.base v → c.suffixChecks j v fs ps = true)
    (behaves : c.base.Behaves σ) (fair : c.fairness.Fair σ) :
    ∀ f ∈ fs, f.Sat (fun i v => j.truth i v = .ok true) σ 0 := by
  induction fs generalizing ps with
  | nil => simp
  | cons f fs ih =>
    have first := checks (σ 0) (.start behaves.1)
    cases ps with
    | nil => contradiction
    | cons a ps =>
      obtain ⟨ns, p⟩ := a
      rw [TemporalContext.suffixChecks] at first
      split at first <;> try contradiction
      rename_i body eq
      have atState : ∀ v, Reached c.base v →
          ((c.forFormula j body).beginsAt ns body v = true ∧ (c.forFormula j body).tight ns p v = true) ∧
          c.suffixChecks j v fs ps = true := by
        intro v r
        have h := checks v r
        simp only [TemporalContext.suffixChecks, eq, Bool.and_eq_true] at h
        exact h
      intro part mem
      rcases List.mem_cons.mp mem with rfl | mem
      · apply Form.plain_sat.mp
        rw [eq, Plain.Sat]
        exact fun n _ => sat_each behaves fair (atState _ (behaves.reached n)).1.1 fun v r => (atState v r).1.2
      · exact ih (fun v r => (atState v r).2) part mem

def BehaviorProof.checkAt (c : TemporalContext) (k : Occurrence) (p : BehaviorProof) (v : V) : Bool :=
  match p, c.at_ k with
  | .suffixes ways ps, some j => c.answered j v && c.goesOn ways v && c.suffixChecks j v j.form.conjuncts ps
  | _, _ => false

def provesBehavior (c : TemporalContext) (k : Occurrence) (all : Tree) : BehaviorProof → Bool
  | .whole p => proves c k all p
  | .suffixes ways ps => (c.at_ k).isSome && all.every (BehaviorProof.checkAt c k (.suffixes ways ps))

/-- A single walk can check closure, steps, refinements and the suffix
products together. Recover all four obligations on the very same tree. -/
theorem separateChecks {s : StepContext} {r : RefineContext} {all t : Tree} {f : V → Bool}
    (each : EachState (fun v => good s.context.base all v && s.heldAt v && goodR r all v && f v) t) :
    Clean s.context.base all t ∧ Held s t ∧ Refines r all t ∧ EachState f t := by
  induction t with
  | leaf => exact ⟨rfl, rfl, rfl, rfl⟩
  | node l v r left right =>
    simp only [EachState, Tree.every, Bool.and_eq_true] at each
    obtain ⟨hl, ⟨⟨⟨safe, step⟩, maps⟩, passes⟩, hr⟩ := each
    obtain ⟨cl, sl, ml, pl⟩ := left hl
    obtain ⟨cr, sr, mr, pr⟩ := right hr
    exact ⟨Clean.node cl safe cr, Held.node sl step sr, Refines.node ml maps mr, EachState.node pl passes pr⟩

/-- Check the properties together so the kernel can reuse reductions of
the steps and fairness clauses. Extract one property's check by its index. -/
theorem provesBehavior_of_each {c : TemporalContext} {k all} {p : BehaviorProof}
    (fs : List (V → Bool)) (i : Nat) (atIndex : fs[i]? = some (BehaviorProof.checkAt c k p))
    (split : (match p with | .whole _ => false | .suffixes .. => true) = true)
    (found : (c.at_ k).isSome = true) (each : EachState (fun v => fs.all (· v)) all) :
    provesBehavior c k all p = true := by
  cases p with
  | whole => contradiction
  | suffixes ways parts =>
    refine Bool.and_eq_true_iff.mpr ⟨found, ?_⟩
    induction all with
    | leaf => rfl
    | node l v r left right =>
      simp only [EachState, Tree.every, Bool.and_eq_true] at each
      exact EachState.node (left each.1)
        (List.all_eq_true.mp each.2.1 _ (List.mem_of_getElem? atIndex)) (right each.2.2)

/-- Either certificate establishes the same property on the original behavior context. -/
theorem checkedPropertyB {g m scope c ps ks k all p} (bound : BoundB g m scope c) (older : SafeB g m scope ps ks)
    (starts : c.program.starts.all all.has = true) (body : Clean c.program all all)
    (h : provesBehavior c.temporal k all p = true) : SafeB g m scope (k :: ps) ks := by
  cases p with
  | whole p => exact propertyB (p := p) bound older starts body h
  | suffixes ways parts =>
    obtain ⟨d, b, safe, props, goals⟩ := older
    cases Except.ok.inj (bound.1.symm.trans b.1)
    refine ⟨c, bound, safe, fun i mem => ?_, goals⟩
    rcases List.mem_cons.mp mem with rfl | mem
    · rw [provesBehavior, Bool.and_eq_true] at h
      obtain ⟨j, at_⟩ := Option.isSome_iff_exists.mp h.1
      have checks (v) (r : Reached c.temporal.base v) :
          (c.temporal.answered j v = true ∧ c.temporal.goesOn ways v = true) ∧
          c.temporal.suffixChecks j v j.form.conjuncts parts = true := by
        simpa only [BehaviorProof.checkAt, at_, Bool.and_eq_true] using Tree.every_mem h.2 (reached_mem starts body v r)
      have on := fun v (r : Reached c.temporal.base v) => (checks v r).1.2
      refine holdsAt at_ ⟨fun v r => TemporalContext.answered_iff.mp (checks v r).1.1, fun v r => ?_,
        fun σ behaves fair => Form.sat_conjuncts.mpr (sat_suffixes (fun v r => (checks v r).2) behaves fair)⟩
      have here := on v r
      cases found : ways.find v with
      | none => simp [TemporalContext.goesOn, found] at here
      | some y => exact goes_on_sound on _ v y r found (Nat.le_refl _)
    · exact props i mem

/-- **One more fair request holds**, by the check of `V11FairRefineCert`. -/
theorem requestB {g m scope c ps ks k all p} (bound : BoundB g m scope c) (older : SafeB g m scope ps ks)
    (safety : ∀ f ∈ c.goals, f.refined.Holds c.refined.steps) (starts : c.program.starts.all all.has = true)
    (body : Clean c.program all all) (h : provesF c.fair k all p = true) : SafeB g m scope ps (k :: ks) := by
  obtain ⟨d, b, safe, props, goals⟩ := older
  cases Except.ok.inj (bound.1.symm.trans b.1)
  refine ⟨c, bound, safe, props, fun i mem => ?_⟩
  rcases List.mem_cons.mp mem with rfl | mem
  · have fair : ∀ f ∈ c.fair.judged, f.refined.Holds c.fair.base.steps := by
      intro f hf
      obtain ⟨e, he, rfl⟩ := List.mem_map.mp hf
      exact safety e he
    obtain ⟨f, hf, place, holds⟩ := provesF_sound (c := c.fair) (reached_mem starts body) fair h
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hf
    exact ⟨e, he, place, holds⟩
  · exact goals i mem

/-! ## Failures -/

/-- Every action and every view of the model's fairness has a meaning on the whole tree. -/
def BehaviorContext.sees (c : BehaviorContext) (all : Tree) : Bool := all.every c.model.expansion.fairness.answered

theorem seesB {c : BehaviorContext} {all} (starts : c.program.starts.all all.has = true)
    (body : Clean c.program all all) (h : c.sees all = true) : c.Sees :=
  fun _ v r => Fairness.answered_iff.mp (Tree.every_mem h (reached_mem starts body v r))

theorem seesB_plain {c : BehaviorContext} (none : c.model.views = []) : c.Sees := fun some_ => absurd none some_

/-- The judged fair request at a place. -/
def BehaviorContext.goalAt (c : BehaviorContext) (k : Occurrence) : Option Goal :=
  c.goals.find? fun f => decide (f.refined.at_ = k)

theorem BehaviorContext.goalAt_some {c : BehaviorContext} {k f} (h : c.goalAt k = some f) :
    f ∈ c.goals ∧ f.refined.at_ = k :=
  ⟨List.mem_of_find?_eq_some h, by simpa using List.find?_some h⟩

/-- The same as `sees` for the spec of a request, at the images of the tree. -/
def BehaviorContext.goalSees (c : BehaviorContext) (k : Occurrence) (all : Tree) : Bool := match c.goalAt k with
  | none => false
  | some f => all.every fun v => f.refined.sees v && f.goals.fairness.answered (f.refined.seen v)

theorem goalSeesB {c : BehaviorContext} {k all} (starts : c.program.starts.all all.has = true)
    (body : Clean c.program all all) (h : c.goalSees k all = true) : ∀ f, c.goalAt k = some f → f.Sees c := by
  intro f at_ _ v r
  simp only [BehaviorContext.goalSees, at_] at h
  have := Tree.every_mem h (reached_mem starts body v r)
  rw [Bool.and_eq_true] at this
  exact ⟨_, Refined.seen_of this.1, Fairness.answered_iff.mp this.2⟩

def BehaviorContext.goalPlain (c : BehaviorContext) (k : Occurrence) : Bool := match c.goalAt k with
  | none => false
  | some f => f.views.isEmpty

theorem goalSeesB_plain {c : BehaviorContext} {k} (h : c.goalPlain k = true) :
    ∀ f, c.goalAt k = some f → f.Sees c := by
  intro f at_ some_
  simp only [BehaviorContext.goalPlain, at_, List.isEmpty_iff] at h
  exact absurd h some_

theorem violationB {g m scope c k l} (bound : BoundB g m scope c) (sees : c.Sees)
    (h : brokenT c.temporal k l = true) : ViolationB g m scope k l := by
  unfold brokenT at h
  split at h
  · rename_i j e
    obtain ⟨mem, place⟩ := TemporalContext.at_some e
    exact ⟨c, bound, sees, j, mem, place, TemporalContext.refutes_sound h⟩
  · cases h

/-- The lasso is a fair behavior of the model and does not keep instance `i` of the spec. -/
def brokenG (c : BehaviorContext) (k : Occurrence) (i : Nat) (l : Loop V) : Bool := match c.goalAt k with
  | none => false
  | some f => match f.goals.fairness.clauses[i]? with
    | none => false
    | some x => c.fair.refutes f.fair x l

theorem brokenB {g m scope c k i l} (bound : BoundB g m scope c) (sees : c.Sees)
    (goal : ∀ f, c.goalAt k = some f → f.Sees c) (h : brokenG c k i l = true) : BrokenB g m scope k i l := by
  unfold brokenG at h
  split at h
  · cases h
  rename_i f e
  split at h
  · cases h
  rename_i x clause
  obtain ⟨mem, place⟩ := BehaviorContext.goalAt_some e
  exact ⟨c, bound, sees, f, mem, place, goal f e, x, clause, FairContext.refutes_sound h⟩

theorem unsafeB {g m scope c tr f} (bound : BoundB g m scope c) (h : brokenR c.fair.whole tr f = true) :
    UnsafeB g m scope tr f := ⟨c, bound, brokenR_sound h⟩

/-! ## No verdict -/

/-- Nothing holds in a model with a reachable state from which no fair behavior goes on. -/
theorem unclosedB {g m scope c v p xs} (bound : BoundB g m scope c) (paths : witnessed c.program xs = true)
    (mem : v ∈ xs.map (·.1)) (h : stops c.temporal v p = true) {ps ks} (safe : SafeB g m scope ps ks) :
    ps = [] ∧ ks = [] := by
  have none : ¬ (ps ≠ [] ∨ ks ≠ []) := by
    intro some_
    obtain ⟨d, b, _, closed⟩ := safe.through some_
    cases Except.ok.inj (bound.1.symm.trans b.1)
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp mem
    exact stops_sound h (closed _ (witnessed_sound paths x hx))
  simpa using none

/-- A reachable state where an action or a view of the model's fairness has no meaning, in a model with a view. -/
def blind (c : BehaviorContext) (xs : List (V × Option V)) (v : V) : Bool :=
  !c.model.views.isEmpty && witnessed c.program xs && mem v (xs.map (·.1)) && !c.model.expansion.fairness.answered v

theorem blindB {g m c xs v} (h : readB g m = .ok c) (no : blind c xs v = true) :
    (∀ scope ps ks, SafeB g m scope ps ks → ps = [] ∧ ks = []) ∧ (∀ scope k l, ¬ ViolationB g m scope k l) ∧
      ∀ scope k i l, ¬ BrokenB g m scope k i l := by
  simp only [blind, Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff] at no
  obtain ⟨⟨⟨views, paths⟩, here⟩, out⟩ := no
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp (mem_iff.mp here)
  refine unseenB h views (witnessed_sound paths x hx) fun a => ?_
  rw [Fairness.answered_iff.mpr a] at out
  cases out

/-- The same for the spec of the request at `k`. -/
def blindGoal (c : BehaviorContext) (k : Occurrence) (xs : List (V × Option V)) (v : V) : Bool := match c.goalAt k with
  | none => false
  | some f => !f.views.isEmpty && witnessed c.program xs && mem v (xs.map (·.1)) &&
      !(f.refined.sees v && f.goals.fairness.answered (f.refined.seen v))

theorem blindB_goal {g m c k xs v} (h : readB g m = .ok c) (no : blindGoal c k xs v = true) :
    (∀ scope ps ks, k ∈ ks → ¬ SafeB g m scope ps ks) ∧ ∀ scope i l, ¬ BrokenB g m scope k i l := by
  unfold blindGoal at no
  split at no
  · cases no
  rename_i f e
  simp only [Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff] at no
  obtain ⟨⟨⟨views, paths⟩, here⟩, out⟩ := no
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp (mem_iff.mp here)
  obtain ⟨hf, rfl⟩ := BehaviorContext.goalAt_some e
  refine unseenB_goal h hf views (witnessed_sound paths x hx) fun a image answers => ?_
  have sees : f.refined.sees x.1 = true := isOk_iff.mpr ⟨a, image⟩
  cases (Refined.seen_of sees).symm.trans image
  rw [sees, Fairness.answered_iff.mpr answers] at out
  cases out

/-- The source is refused, for the reason that a control expects. -/
def refusedB (g : Graph) (m : String) (why : String) : Bool :=
  match readB g m with
  | .error (.gap (.construct w _)) | .error (.gap (.frame w)) | .error (.gap (.name w))
  | .error (.admission w) => w == why
  | _ => false

/-- A model that is refused has no verdict of any kind. -/
theorem silentB {g m why} (h : refusedB g m why = true) :
    (∀ scope ps ks, ¬ SafeB g m scope ps ks) ∧ (∀ scope k l, ¬ ViolationB g m scope k l) ∧
      (∀ scope k i l, ¬ BrokenB g m scope k i l) ∧ ∀ scope tr f, ¬ UnsafeB g m scope tr f := by
  have none : ∀ c, readB g m ≠ .ok c := by
    intro c e
    simp [refusedB, e] at h
  exact ⟨fun _ _ _ ⟨c, b, _⟩ => none c b.1, fun _ _ _ ⟨c, b, _⟩ => none c b.1,
    fun _ _ _ _ ⟨c, b, _⟩ => none c b.1, fun _ _ _ ⟨c, b, _⟩ => none c b.1⟩

end F0.V11
