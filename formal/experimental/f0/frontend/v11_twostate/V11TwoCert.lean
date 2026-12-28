import V11Two
import V11TemporalCert

/-!
# Certificates for properties with binders and predicates of a step

As `V11TemporalCert`, whose tables, lassos, fairness marks and emptiness check are used as they are. The product differs in
one place: an arc from `v` to `w` asks the predicates at the history `[v, w]`, and `v` itself is among the places
that `w` is taken from, so the stutter is an arc. No guess is dropped at a node for what its predicates say there,
since a predicate of a step has no answer at a node.

A certificate has all the arcs, the stutters too, and the kernel computes them again. One without a stutter is refused.

A property holds if each of its conjuncts does (`Form.sat_conjuncts`), and each has a product of its own, as the engine
judges each. A binder `all` at the root is a conjunction, and one product of twelve conjuncts would have 2^24 guesses at
each state.

Nothing that a search proposes is trusted. No statement depends on this file.
-/

namespace F0.V11
open F0.Canonical (Coverage)
open Surface (Graph)
open SourceSem (Res)

/-! ## What a step says -/

def JudgedTwo.reads (j : JudgedTwo) (i : Nat) (h : V) : Bool :=
  match j.truth i h with | .ok b => b | _ => false

theorem JudgedTwo.reads_iff {j : JudgedTwo} {i h} : j.reads i h = true ↔ j.truth i h = .ok true := by
  unfold JudgedTwo.reads
  split
  · rename_i b e
    rw [e]
    simp
  · rename_i no
    simp only [Bool.false_eq_true, false_iff]
    exact no true

/-- The states that may come after `v` in a behavior, `v` itself first. -/
def Program.movesWithStutter (p : Program) (v : V) : List V := v :: legal.steps p v

theorem Program.movesWithStutter_iff {p : Program} {v w} : w ∈ p.movesWithStutter v ↔ p.Moves v w := by
  simp only [Program.movesWithStutter, List.mem_cons, mem_steps_iff, Program.Moves]

def TwoContext.answered (c : TwoContext) (j : JudgedTwo) (v : V) : Bool :=
  ((c.base.movesWithStutter v).all fun w => j.form.atoms.all fun i => isOk (j.truth i (.list [v, w]))) &&
    c.fairness.clauses.all fun k => isOk (c.fairness.changes k v)

theorem TwoContext.answered_iff {c : TwoContext} {j v} : c.answered j v = true ↔ c.Answers j v := by
  simp only [TwoContext.answered, Bool.and_eq_true, List.all_eq_true, isOk_iff, Program.movesWithStutter_iff]
  exact ⟨fun h => ⟨h.1, h.2⟩, fun h => ⟨h.1, h.2⟩⟩

/-! ## A lasso that breaks a property -/

/-- The history of a lasso. -/
def Loop.history (l : Loop V) : Loop V := l.steps.map fun e => .list [e.1, e.2]

theorem Loop.run_history (l : Loop V) : l.history.run = _root_.F0.V11.history l.run := by
  funext n
  rw [Loop.history, Loop.run_map, Loop.run_steps]
  rfl

def TwoContext.refutes (c : TwoContext) (j : JudgedTwo) (l : Loop V) : Bool :=
  mem (l.run 0) c.base.starts && l.states.all (legal.good' c.base) &&
    (match c.temporal.refined.opens (l.run 0) with | .ok none => true | _ => false) &&
    (l.steps.states.all fun e => c.temporal.still e.1 e.2) && l.states.all (c.answered j) && c.temporal.fairly l &&
    !(j.form.table j.reads l.history).run 0

theorem TwoContext.refutes_sound {c : TwoContext} {j l} (h : c.refutes j l = true) : c.Refutes j l.run := by
  simp only [TwoContext.refutes, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨start, clean⟩, opens⟩, quiet⟩, answers⟩, fair⟩, fails⟩ := h
  obtain ⟨runs, fair⟩ := TemporalContext.fairly_sound fair
  have quiet : ∀ n, c.temporal.still (l.run n) (l.run (n + 1)) = true := fun n => by
    have := quiet _ (l.steps.run_mem n)
    rwa [Loop.run_steps] at this
  refine ⟨⟨mem_iff.mp start, runs⟩, fun n => good_diagnostic (clean _ (l.run_mem n)), ?_, fun n => ?_, fun n => ?_,
    fun n => TwoContext.answered_iff.mp (answers _ (l.run_mem n)), fair, fun sat => ?_⟩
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
  · unfold JudgedTwo.Sat at sat
    rw [← l.run_history] at sat
    have := (Form.table_sat (fun i v => JudgedTwo.reads_iff)).mpr sat
    rw [this] at fails
    cases fails

/-! ## The product -/

/-- The marks of the arc from `v` to `w`. -/
def TwoContext.marks (c : TwoContext) (j : JudgedTwo) (ps : List Plain) (v : V) (bs : List Bool) (w : V) : List Nat :=
  let ks := c.fairness.clauses
  fairMarks c.fairness v w 0 ks ++ bodyMarks (j.reads · (.list [v, w])) ps bs (2 * ks.length) ps

def TwoContext.conds (c : TwoContext) (ps : List Plain) : List Cond :=
  let ks := c.fairness.clauses
  fairConds 0 ks ++ bodyConds (2 * ks.length) ps

def TwoContext.arcsTo (c : TwoContext) (j : JudgedTwo) (ps : List Plain) (ns : Nodes) (v : V) (bs : List Bool) (i : Nat)
    (w : V) : Option (List Arc) :=
  let marks := c.marks j ps v bs w
  joined (((vectors ps.length).filter fun cs => carries (j.reads · (.list [v, w])) ps bs cs).map fun cs =>
    (ns.number w cs).map fun k => [⟨i, k, marks⟩])

def TwoContext.arcs (c : TwoContext) (j : JudgedTwo) (f : Form Nat) (ns : Nodes) : Option (List Arc) :=
  joined (ns.toList.flatMap fun (v, rows) => rows.flatMap fun (bs, i) =>
    (c.base.movesWithStutter v).map (c.arcsTo j f.plain.bodies ns v bs i))

/-- Each start is there with every guess by which `f` may fail, whatever comes next. -/
def TwoContext.begins (c : TwoContext) (j : JudgedTwo) (f : Form Nat) (ns : Nodes) : Bool :=
  let ps := f.plain.bodies
  c.base.starts.all fun v => (c.base.movesWithStutter v).all fun w => (vectors ps.length).all fun bs =>
    f.plain.value (j.reads · (.list [v, w])) ps bs || (ns.number v bs).isSome

/-- **No fair run that breaks `f` goes through its product.** `f` speaks of the predicates of `j`. -/
theorem TwoContext.sat_all {c : TwoContext} {j f ns es p} (first : c.begins j f ns = true)
    (arcs : c.arcs j f ns = some es) (dead : Empty.check (c.conds f.plain.bodies) p es = true) :
    ∀ σ, c.base.Behaves σ → c.fairness.Fair σ → f.Sat (fun i h => j.truth i h = .ok true) (history σ) 0 := by
  classical
  intro σ behaves fair
  refine Decidable.byContradiction fun no => ?_
  let P : Nat → V → Prop := fun i h => j.truth i h = .ok true
  have same : ∀ i v, j.reads i v = true ↔ P i v := fun i v => JudgedTwo.reads_iff
  let ps := f.plain.bodies
  have closed : ∀ p ∈ ps, ∀ q ∈ p.bodies, q ∈ ps := fun p hp => Plain.bodies_closed hp
  let τ := history σ
  have step : ∀ n i, ns.number (σ n) (truths P τ ps n) = some i →
      ∃ k, ns.number (σ (n + 1)) (truths P τ ps (n + 1)) = some k ∧
        ⟨i, k, c.marks j ps (σ n) (truths P τ ps n) (σ (n + 1))⟩ ∈ es := by
    intro n i here
    obtain ⟨rows, found, row⟩ := Option.bind_eq_some_iff.mp here
    have next : σ (n + 1) ∈ c.base.movesWithStutter (σ n) := Program.movesWithStutter_iff.mpr (behaves.2 n)
    obtain ⟨ys, one, sub⟩ := joined_mem arcs (List.mem_flatMap.mpr ⟨_, Map.mem_of_find found,
      List.mem_flatMap.mpr ⟨_, numberOf_mem row, List.mem_map.mpr ⟨_, next, rfl⟩⟩⟩)
    have right : truths P τ ps (n + 1) ∈ (vectors ps.length).filter fun cs =>
        carries (j.reads · (.list [σ n, σ (n + 1)])) ps (truths P τ ps n) cs := by
      refine List.mem_filter.mpr ⟨?_, ?_⟩
      · have := @mem_vectors (truths P τ ps (n + 1))
        rwa [show (truths P τ ps (n + 1)).length = ps.length by simp [truths]] at this
      · exact carries_truths (σ := τ) (n := n) same closed
    obtain ⟨zs, z, sub'⟩ := joined_mem one (List.mem_map.mpr ⟨_, right, rfl⟩)
    cases there : ns.number (σ (n + 1)) (truths P τ ps (n + 1)) with
    | none => rw [there] at z; cases z
    | some k =>
      rw [there] at z
      cases z
      exact ⟨k, rfl, sub _ (sub' _ (List.mem_singleton.mpr rfl))⟩
  have value := value_truths (n := 0) (σ := τ) same (f := f.plain) (ps := ps) fun _ h => h
  have fails : ¬ f.plain.Sat P τ 0 := fun s => no (Form.plain_sat.mp s)
  have start : (ns.number (σ 0) (truths P τ ps 0)).isSome = true := by
    have one := List.all_eq_true.mp (List.all_eq_true.mp first _ behaves.1) _
      (Program.movesWithStutter_iff.mpr (behaves.2 0))
    have all := List.all_eq_true.mp one (truths P τ ps 0) (by
      have := @mem_vectors (truths P τ ps 0)
      rwa [show (truths P τ ps 0).length = ps.length by simp [truths]] at this)
    have : f.plain.value (j.reads · (.list [σ 0, σ (0 + 1)])) ps (truths P τ ps 0) =
        decide (f.plain.Sat P τ 0) := value
    simp only [Nat.zero_add] at this
    rw [this] at all
    simpa [fails] using all
  have inside : ∀ n, ∃ i, ns.number (σ n) (truths P τ ps n) = some i := by
    intro n
    induction n with
    | zero => exact Option.isSome_iff_exists.mp start
    | succ n ih =>
      obtain ⟨i, here⟩ := ih
      obtain ⟨k, there, _⟩ := step n i here
      exact ⟨k, there⟩
  let at_ := fun n => ((ns.number (σ n) (truths P τ ps n)).getD 0)
  have place : ∀ n, ns.number (σ n) (truths P τ ps n) = some (at_ n) := by
    intro n
    obtain ⟨i, e⟩ := inside n
    simp only [at_, e, Option.getD_some]
  let e : Nat → Arc := fun n => ⟨at_ n, at_ (n + 1), c.marks j ps (σ n) (truths P τ ps n) (σ (n + 1))⟩
  refine Empty.sound (cs := c.conds ps) (e := e) (fun n => rfl) ?_ dead 0 fun m _ => ?_
  · intro d hd
    rcases List.mem_append.mp hd with hd | hd
    · exact fair_met (n := 0) fair (fun m d h => List.mem_append_left _ h) d hd
    · exact body_met (σ := τ) same closed (fun _ h => h) (fun m d h => List.mem_append_right _ h) d hd
  · obtain ⟨k, there, mem⟩ := step m _ (place m)
    rw [place] at there
    cases there
    exact mem

/-! ## Results -/

/-- The judged property at a place. -/
def TwoContext.at_ (c : TwoContext) (k : Occurrence) : Option JudgedTwo :=
  c.judged.find? fun j => decide (j.at_ = k)

theorem TwoContext.at_some {c : TwoContext} {k j} (h : c.at_ k = some j) : j ∈ c.judged ∧ j.at_ = k :=
  ⟨List.mem_of_find?_eq_some h, by simpa using List.find?_some h⟩

def brokenTwo (c : TwoContext) (k : Occurrence) (l : Loop V) : Bool :=
  match c.at_ k with | some j => c.refutes j l | none => false

theorem brokenTwo_sound {c k l} (h : brokenTwo c k l = true) :
    ∃ j ∈ c.judged, j.at_ = k ∧ c.Refutes j l.run := by
  unfold brokenTwo at h
  split at h
  · rename_i j e
    obtain ⟨mem, place⟩ := TwoContext.at_some e
    exact ⟨j, mem, place, TwoContext.refutes_sound h⟩
  · cases h

theorem violationTwo {g m scope c k l} (bound : BoundTwo g m scope c) (h : brokenTwo c k l = true) :
    ViolationTwo g m scope k l :=
  ⟨c, bound, brokenTwo_sound h⟩

/-- The product of `f` has no fair run that breaks it. `p` is a `Proof` as for `V11TemporalCert`, without its ways. -/
def TwoContext.part (c : TwoContext) (j : JudgedTwo) (f : Form Nat) (p : Proof) : Bool :=
  c.begins j f p.nodes && decide (c.arcs j f p.nodes = some p.arcs) && Empty.check (c.conds f.plain.bodies) p.empty p.arcs

/-- One proof for each conjunct, in their order. -/
def TwoContext.parts (c : TwoContext) (j : JudgedTwo) : List (Form Nat) → List Proof → Bool
  | [], [] => true
  | f :: fs, p :: ps => c.part j f p && c.parts j fs ps
  | _, _ => false

theorem TwoContext.parts_mem {c : TwoContext} {j} : ∀ {fs ps}, c.parts j fs ps = true →
    ∀ f ∈ fs, ∃ p, c.part j f p = true
  | [], _, _, _, mem => by cases mem
  | _ :: _, [], h, _, _ => by cases h
  | _ :: _, p :: _, h, _, mem => by
    simp only [TwoContext.parts, Bool.and_eq_true] at h
    rcases List.mem_cons.mp mem with rfl | mem
    · exact ⟨p, h.1⟩
    · exact parts_mem h.2 _ mem

theorem TwoContext.sat_parts {c : TwoContext} {j ps} (h : c.parts j j.form.conjuncts ps = true) :
    ∀ σ, c.base.Behaves σ → c.fairness.Fair σ → j.Sat σ := by
  intro σ behaves fair
  refine Form.sat_conjuncts.mpr fun f mem => ?_
  obtain ⟨p, part⟩ := TwoContext.parts_mem h f mem
  simp only [TwoContext.part, Bool.and_eq_true, decide_eq_true_eq] at part
  exact TwoContext.sat_all part.1.1 part.1.2 part.2 σ behaves fair

/-- The ways of the first proof show that a fair behavior goes on from every state. -/
def waysFirst : List Proof → Map Way
  | p :: _ => p.ways
  | [] => .leaf

/-- Everything that a proof must pass for the property at a place. -/
def provesTwo (c : TwoContext) (k : Occurrence) (all : Tree) (ps : List Proof) : Bool :=
  match c.at_ k with
  | none => false
  | some j => all.every (c.answered j) && closes c.temporal all (waysFirst ps) && c.parts j j.form.conjuncts ps

/-- Check one conjunct per kernel reduction. The remainder still has to pass, so a missing
or extra proof cannot disappear at a cut. -/
theorem TwoContext.parts_step {c : TwoContext} {j : JudgedTwo} {fs ps i}
    (first : c.parts j ((List.drop i fs).take 1) ((List.drop i ps).take 1) = true)
    (rest : c.parts j (fs.drop (i + 1)) (ps.drop (i + 1)) = true) :
    c.parts j (fs.drop i) (ps.drop i) = true := by
  rw [← List.drop_drop (l := fs), ← List.drop_drop (l := ps)] at rest
  cases h : fs.drop i <;> cases e : ps.drop i <;> rw [h, e] at first rest
  · rfl
  · cases first
  · cases first
  · rename_i f fs' p ps'
    change (c.part j f p && true) = true at first
    exact Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mp first).1, rest⟩

theorem TwoContext.parts_zero {c : TwoContext} {j : JudgedTwo} {fs ps}
    (checked : c.parts j (List.drop 0 fs) (List.drop 0 ps) = true) :
    c.parts j fs ps = true := by
  simpa only [List.drop_zero] using checked

/-- Reassemble the very same check from the state, continuation and conjunct checks. -/
theorem provesTwo_of_parts {c : TwoContext} {k} {all : Tree} {ps j} (found : c.at_ k = some j)
    (answers : all.every (c.answered j) = true)
    (closed : closes c.temporal all (waysFirst ps) = true)
    (parts : c.parts j j.form.conjuncts ps = true) : provesTwo c k all ps = true := by
  simp [provesTwo, found, answers, closed, parts]

theorem provesTwo_sound {c : TwoContext} {k all ps} (reached : ∀ v, Reached c.base v → all.Mem v)
    (h : provesTwo c k all ps = true) : ∃ j ∈ c.judged, j.at_ = k ∧ c.Holds j := by
  unfold provesTwo at h
  split at h
  · cases h
  · rename_i j e
    obtain ⟨mem, place⟩ := TwoContext.at_some e
    simp only [Bool.and_eq_true] at h
    obtain ⟨⟨answers, closed⟩, parts⟩ := h
    exact ⟨j, mem, place, fun v r => TwoContext.answered_iff.mp (Tree.every_mem answers (reached v r)),
      fun v r => closes_sound closed v (reached v r), TwoContext.sat_parts parts⟩

theorem boundT_of_boundTwo {g m scope c} (h : BoundTwo g m scope c) : BoundT g m scope c.temporal :=
  ⟨(readTwo_parts h.1).1, h.2⟩

/-- Add a property that is judged here. Start with `safeTwo_nil`. -/
theorem holdsTwo {g m scope c ks ps k all p} (bound : BoundTwo g m scope c) (older : SafeTwo g m scope ks ps)
    (starts : c.base.starts.all all.has = true) (body : Clean c.base all all) (h : provesTwo c k all p = true) :
    SafeTwo g m scope ks (k :: ps) := by
  obtain ⟨safe, d, b, holds⟩ := older
  cases Except.ok.inj (bound.1.symm.trans b.1)
  refine ⟨safe, c, bound, fun i mem => ?_⟩
  rcases List.mem_cons.mp mem with rfl | mem
  · exact provesTwo_sound (reached_mem starts body) h
  · exact holds i mem

theorem safeTwo_nil {g m scope c ks} (bound : BoundTwo g m scope c) (safe : SafeT g m scope ks) :
    SafeTwo g m scope ks [] :=
  ⟨safe, c, bound, by simp⟩

/-! ## Never both -/

theorem TwoContext.exclusive {c : TwoContext} {j σ} (h : c.Holds j) : ¬ c.Refutes j σ :=
  fun r => r.fails (h.sat σ r.behaves r.fair)

/-- No property has both a lasso and a proof. -/
theorem never_both {c : TwoContext} {k l all ps} (broken : brokenTwo c k l = true) :
    provesTwo c k all ps = false := by
  refine Bool.eq_false_iff.mpr fun proved => ?_
  unfold brokenTwo at broken
  unfold provesTwo at proved
  split at broken
  · rename_i j e
    rw [e] at proved
    simp only [Bool.and_eq_true] at proved
    have r := TwoContext.refutes_sound broken
    exact r.fails (TwoContext.sat_parts proved.2 _ r.behaves r.fair)
  · cases broken

end F0.V11
