import V11Confined
import V11FairRefineCert

/-!
# Certificates for temporal properties within constraints

The kernel checks a trace or a lasso on which a property fails, or that it holds on a set of states that has every one within
the constraints (`insideC`). A formula on a lasso, the product and `Empty` are those of `V11TemporalCert`. What differs is the graph:
its steps are the raw ones that the constraints let through (`onward`), and its starts the admitted ones. The parts about states and
steps look at the raw starts and the raw steps, wherever they lead.

Nothing that a search proposes is trusted, and no statement depends on this file.
-/

namespace F0.V11
open F0.Canonical (Coverage)
open Surface (Graph)
open SourceSem (Res)

/-! ## The graph of the admitted steps -/

def onward (c : Context) (v : V) : List V := (legal.steps c.base v).filter (admitted c (some v))

theorem mem_onward {c : Context} {v w} : w ∈ onward c v ↔ w ∈ c.base.edges v ∧ c.lets (some v) w = .ok true := by
  rw [onward, List.mem_filter, mem_steps_iff, admitted_iff]

def Context.goes (c : Context) (v w : V) : Bool := w.same v || mem w (onward c v)

theorem Context.goes_iff {c : Context} {v w} : c.goes v w = true ↔ c.Moves v w := by
  simp only [Context.goes, Bool.or_eq_true, same_iff, mem_iff, mem_onward, Context.Moves]

/-- The model as `V11TemporalCert` takes one, for what it says of a step and of the marks of the fairness. -/
def ConfinedContext.strict (c : ConfinedContext) : TemporalContext := ⟨c.refined, c.fairness, [], []⟩

/-- Every step of the lasso is one within the constraints, and its loop is fair. -/
def ConfinedContext.fairly (c : ConfinedContext) (l : Loop V) : Bool :=
  (l.steps.states.all fun e => c.context.goes e.1 e.2) && c.fairness.clauses.all (c.fairness.kept l)

theorem ConfinedContext.fairly_sound {c : ConfinedContext} {l} (h : c.fairly l = true) :
    c.context.Runs l.run ∧ c.fairness.Fair l.run := by
  simp only [ConfinedContext.fairly, Bool.and_eq_true, List.all_eq_true] at h
  refine ⟨fun n => ?_, fun k hk => Fairness.kept_sound (h.2 k hk)⟩
  have := h.1 _ (l.steps.run_mem n)
  rw [Loop.run_steps] at this
  exact Context.goes_iff.mp this

/-! ## A property fails -/

def said : Res Bool → Bool
  | .ok b => b
  | _ => false

theorem said_iff {r : Res Bool} : said r = true ↔ r = .ok true := by
  cases r <;> simp [said]

def denied : Res Bool → Bool
  | .ok b => !b
  | _ => false

theorem denied_iff {r : Res Bool} : denied r = true ↔ r = .ok false := by
  cases r <;> simp [denied]

def isNone {α} : Res (Option α) → Bool
  | .ok none => true
  | _ => false

theorem isNone_iff {α} {r : Res (Option α)} : isNone r = true ↔ r = .ok none := by
  unfold isNone
  split
  · simp
  · rename_i no
    simp only [Bool.false_eq_true, false_iff]
    exact no

def ConfinedContext.visits (c : ConfinedContext) : List V → Bool
  | [] => false
  | [v] => mem v c.base.starts && isOk (c.context.lets none v) && c.base.sound v && isNone (c.refined.opens v)
  | w :: v :: before => legal c.base (v :: before) && c.context.passes (v :: before) &&
      c.refined.steps.quietly (v :: before) && c.refined.quietly (v :: before) && mem w (legal.steps c.base v) &&
      settles c.context ⟨v, w⟩ && c.refined.steps.keeps v w && isNone (c.refined.moves ⟨v, w⟩)

theorem ConfinedContext.visits_sound {c : ConfinedContext} : ∀ {tr}, c.visits tr = true → c.Visits tr
  | [], h => by cases h
  | [v], h => by
    simp only [ConfinedContext.visits, Bool.and_eq_true] at h
    obtain ⟨⟨⟨raw, answered⟩, sound⟩, opens⟩ := h
    exact ⟨mem_iff.mp raw, isOk_iff.mp answered, sound, isNone_iff.mp opens⟩
  | w :: v :: before, h => by
    simp only [ConfinedContext.visits, Bool.and_eq_true] at h
    obtain ⟨⟨⟨⟨⟨⟨⟨a, b⟩, d⟩, e⟩, i⟩, j⟩, l⟩, n⟩ := h
    obtain ⟨path, clean⟩ := legal_sound a
    exact ⟨path, b, clean, StepContext.quietly_sound d, RefineContext.quietly_sound e, mem_steps i, settles_sound j,
      StepContext.keeps_iff.mp l, isNone_iff.mp n⟩

def JudgedQ.fails (j : JudgedQ) (tr : List V) : Duty → Bool
  | .initial p => match tr with | [v] => denied (j.now p v) | _ => false
  | .invariant p => match tr with | w :: _ => denied (j.now p w) | _ => false
  | .step p => match tr with | w :: v :: _ => !w.same v && denied (j.over p ⟨v, w⟩) | _ => false
  | .live _ => false

theorem JudgedQ.fails_sound {j : JudgedQ} {tr d} (h : j.fails tr d = true) : j.Fails d tr := by
  unfold JudgedQ.fails at h
  split at h <;> try contradiction
  · split at h <;> try contradiction
    exact denied_iff.mp h
  · split at h <;> try contradiction
    exact denied_iff.mp h
  · split at h <;> try contradiction
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at h
    exact ⟨fun e => (by rw [same_iff.mpr e] at h; cases h.1), denied_iff.mp h.2⟩

def ConfinedContext.breaks (c : ConfinedContext) (j : JudgedQ) (tr : List V) : Bool := c.visits tr && j.duties.any (j.fails tr)

theorem ConfinedContext.breaks_sound {c : ConfinedContext} {j tr} (h : c.breaks j tr = true) : c.Breaks j tr := by
  simp only [ConfinedContext.breaks, Bool.and_eq_true, List.any_eq_true] at h
  obtain ⟨visits, d, hd, fails⟩ := h
  exact ⟨ConfinedContext.visits_sound visits, d, hd, JudgedQ.fails_sound fails⟩

def JudgedQ.answered (j : JudgedQ) (p : Form Nat) (v : V) : Bool := p.atoms.all fun i => isOk ((j.about p).truth i v)

theorem JudgedQ.answered_iff {j : JudgedQ} {p v} :
    j.answered p v = true ↔ ∀ i ∈ p.atoms, ∃ b, (j.about p).truth i v = .ok b := by
  simp only [JudgedQ.answered, List.all_eq_true, isOk_iff]

/-- The part about the whole behavior that is false on the lasso. -/
def JudgedQ.failsOn (j : JudgedQ) (l : Loop V) : Duty → Bool
  | .live p => l.states.all (j.answered p) && !(p.table (j.about p).reads l).run 0
  | _ => false

/-- Is the lasso a fair behavior within the constraints that breaks the property, and nothing older? -/
def ConfinedContext.refutes (c : ConfinedContext) (j : JudgedQ) (l : Loop V) : Bool :=
  mem (l.run 0) c.base.starts && admitted c.context none (l.run 0) && l.states.all (legal.good' c.base) &&
    isNone (c.refined.opens (l.run 0)) && (l.steps.states.all fun e => c.strict.still e.1 e.2) &&
    l.states.all c.fairness.answered && c.fairly l && j.duties.any (j.failsOn l)

theorem ConfinedContext.refutes_sound {c : ConfinedContext} {j l} (h : c.refutes j l = true) : c.Refutes j l.run := by
  simp only [ConfinedContext.refutes, Bool.and_eq_true, List.all_eq_true, List.any_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨start, ok⟩, clean⟩, opens⟩, quiet⟩, answers⟩, fair⟩, d, hd, fails⟩ := h
  obtain ⟨runs, fair⟩ := ConfinedContext.fairly_sound fair
  have quiet : ∀ n, c.strict.still (l.run n) (l.run (n + 1)) = true := fun n => by
    have := quiet _ (l.steps.run_mem n)
    rwa [Loop.run_steps] at this
  refine ⟨⟨mem_iff.mp start, admitted_iff.mp ok, runs⟩, fun n => good_diagnostic (clean _ (l.run_mem n)),
    isNone_iff.mp opens, fun n => ?_, fun n => ?_, fun n => Fairness.answered_iff.mp (answers _ (l.run_mem n)), fair, ?_⟩
  · have := quiet n
    simp only [TemporalContext.still, Bool.and_eq_true] at this
    exact StepContext.keeps_iff.mp this.1
  · have := quiet n
    simp only [TemporalContext.still, Bool.and_eq_true] at this
    have k := this.2
    split at k
    · assumption
    · cases k
  · unfold JudgedQ.failsOn at fails
    split at fails
    · rename_i p
      simp only [Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true'] at fails
      refine ⟨p, hd, fun n => JudgedQ.answered_iff.mp (fails.1 _ (l.run_mem n)), fun sat => ?_⟩
      have := (Form.table_sat (fun i v => JudgedT.reads_iff)).mpr sat
      exact Bool.noConfusion (this.symm.trans fails.2)
    · cases fails

/-- The judged property at a place. -/
def ConfinedContext.at_ (c : ConfinedContext) (k : Occurrence) : Option JudgedQ := c.judged.find? fun j => decide (j.at_ = k)

theorem ConfinedContext.at_some {c : ConfinedContext} {k j} (h : c.at_ k = some j) : j ∈ c.judged ∧ j.at_ = k :=
  ⟨List.mem_of_find?_eq_some h, by simpa using List.find?_some h⟩

def brokenQ (c : ConfinedContext) (k : Occurrence) (tr : List V) : Bool :=
  match c.at_ k with | some j => c.breaks j tr | none => false

def refutedQ (c : ConfinedContext) (k : Occurrence) (l : Loop V) : Bool :=
  match c.at_ k with | some j => c.refutes j l | none => false

theorem violationQ {g m scope c k tr} (bound : BoundQ g m scope c) (h : brokenQ c k tr = true) : BrokenQ g m scope k tr := by
  unfold brokenQ at h
  split at h
  · rename_i j e
    obtain ⟨mem, place⟩ := ConfinedContext.at_some e
    exact ⟨c, bound, j, mem, place, ConfinedContext.breaks_sound h⟩
  · cases h

theorem lassoQ {g m scope c k l} (bound : BoundQ g m scope c) (h : refutedQ c k l = true) : RefutedQ g m scope k l := by
  unfold refutedQ at h
  split at h
  · rename_i j e
    obtain ⟨mem, place⟩ := ConfinedContext.at_some e
    exact ⟨c, bound, j, mem, place, ConfinedContext.refutes_sound h⟩
  · cases h

/-! ## A fair behavior from every state -/

def leadsQ (c : ConfinedContext) (ways : Map Way) (v : V) : Way → Bool
  | .loop l => l.stem.isEmpty && l.head.same v && c.fairly l
  | .step n w => mem w (onward c.context v) && match ways.find w with | some x => Nat.blt x.left n | none => false

/-- Every state of the set has a way, and every way leads to a fair loop by admitted steps. -/
def closesQ (c : ConfinedContext) (all : Tree) (ways : Map Way) : Bool :=
  (all.every fun v => (ways.find v).isSome) && ways.toList.all fun x => leadsQ c ways x.1 x.2

theorem ConfinedContext.Continues.before {c : ConfinedContext} {v w} (h : c.Continues w) (e : c.context.Moves v w) :
    c.Continues v := by
  obtain ⟨σ, rfl, runs, fair⟩ := h
  refine ⟨fun | 0 => v | n + 1 => σ n, rfl, fun | 0 => e | n + 1 => runs n, ?_⟩
  exact (Fairness.fair_shift (n := 1) fun i => by rw [Nat.add_comm]).mpr fair

theorem waysQ_sound {c : ConfinedContext} {ways} (h : ∀ x ∈ ways.toList, leadsQ c ways x.1 x.2 = true) :
    ∀ n v x, ways.find v = some x → x.left ≤ n → c.Continues v := by
  intro n
  induction n with
  | zero =>
    intro v x found le
    have k := h _ (Map.mem_of_find found)
    cases x with
    | loop l =>
      simp only [leadsQ, Bool.and_eq_true] at k
      obtain ⟨⟨none, head⟩, fair⟩ := k
      obtain ⟨runs, fair⟩ := ConfinedContext.fairly_sound fair
      refine ⟨l.run, ?_, runs, fair⟩
      rw [Loop.run, List.isEmpty_iff.mp none, ← same_iff.mp head]
      simp [Loop.after]
    | step m w =>
      simp only [leadsQ, Bool.and_eq_true] at k
      have k := k.2
      split at k
      · have := Nat.blt_eq.mp k
        simp only [Way.left] at le
        omega
      · cases k
  | succ n ih =>
    intro v x found le
    cases x with
    | loop l => exact ih v _ found (Nat.zero_le _)
    | step m w =>
      have k := h _ (Map.mem_of_find found)
      simp only [leadsQ, Bool.and_eq_true] at k
      obtain ⟨go, k⟩ := k
      split at k
      · rename_i y next
        have := Nat.blt_eq.mp k
        simp only [Way.left] at le
        exact (ih w y next (by omega)).before (.inr (mem_onward.mp (mem_iff.mp go)))
      · cases k

theorem closesQ_sound {c : ConfinedContext} {all ways} (h : closesQ c all ways = true) : ∀ v, all.Mem v → c.Continues v := by
  simp only [closesQ, Bool.and_eq_true, List.all_eq_true] at h
  intro v m
  obtain ⟨x, found⟩ := Option.isSome_iff_exists.mp (Tree.every_mem h.1 m)
  exact waysQ_sound (fun x hx => h.2 x hx) _ v x found (Nat.le_refl _)

/-! ## The product over the admitted steps -/

/-- `Product.arcs`, with `next` for the steps of the model. -/
def Product.arcsBy (next : V → List V) (x : Product) (ns : Nodes) : Option (List Arc) :=
  joined (ns.toList.flatMap fun (v, rows) => rows.flatMap fun (bs, i) => (v :: next v).map (x.arcsTo ns v bs i))

/-- **No fair run goes through the product.** As `Product.none`, for a run by `next`. -/
theorem Product.noneBy {next : V → List V} {x : Product} {ns es p} {P : Nat → V → Prop} {σ : Nat → V}
    (same : ∀ i v, x.values i v = true ↔ P i v) (closed : ∀ p ∈ x.bodies, ∀ q ∈ p.bodies, q ∈ x.bodies)
    (arcs : x.arcsBy next ns = some es) (dead : Empty.check x.conds p es = true)
    (runs : ∀ n, σ (n + 1) = σ n ∨ σ (n + 1) ∈ next (σ n)) (fair : x.context.fairness.Fair σ)
    (first : (ns.number (σ 0) (truths P σ x.bodies 0)).isSome = true) : False := by
  have step : ∀ n i, ns.number (σ n) (truths P σ x.bodies n) = some i →
      ∃ k, ns.number (σ (n + 1)) (truths P σ x.bodies (n + 1)) = some k ∧
        ⟨i, k, x.marks (σ n) (truths P σ x.bodies n) (σ (n + 1))⟩ ∈ es := by
    intro n i here
    obtain ⟨rows, found, row⟩ := Option.bind_eq_some_iff.mp here
    have there : σ (n + 1) ∈ σ n :: next (σ n) := by
      rcases runs n with stays | goes
      · exact stays ▸ List.mem_cons_self
      · exact List.mem_cons_of_mem _ goes
    obtain ⟨ys, one, sub⟩ := joined_mem arcs (List.mem_flatMap.mpr ⟨_, Map.mem_of_find found,
      List.mem_flatMap.mpr ⟨_, numberOf_mem row, List.mem_map.mpr ⟨_, there, rfl⟩⟩⟩)
    have right : truths P σ x.bodies (n + 1) ∈ (vectors x.bodies.length).filter fun cs =>
        carries (x.values · (σ n)) x.bodies (truths P σ x.bodies n) cs &&
          viable (x.values · (σ (n + 1))) x.bodies cs := by
      refine List.mem_filter.mpr ⟨?_, ?_⟩
      · have := @mem_vectors (truths P σ x.bodies (n + 1))
        rwa [show (truths P σ x.bodies (n + 1)).length = x.bodies.length by simp [truths]] at this
      · rw [carries_truths same closed, viable_truths same closed, Bool.and_self]
    obtain ⟨zs, z, sub'⟩ := joined_mem one (List.mem_map.mpr ⟨_, right, rfl⟩)
    cases to : ns.number (σ (n + 1)) (truths P σ x.bodies (n + 1)) with
    | none => rw [to] at z; cases z
    | some k =>
      rw [to] at z
      cases z
      exact ⟨k, rfl, sub _ (sub' _ (List.mem_singleton.mpr rfl))⟩
  have inside : ∀ n, ∃ i, ns.number (σ n) (truths P σ x.bodies n) = some i := by
    intro n
    induction n with
    | zero => exact Option.isSome_iff_exists.mp first
    | succ n ih =>
      obtain ⟨i, here⟩ := ih
      obtain ⟨k, there, _⟩ := step n i here
      exact ⟨k, there⟩
  let at_ := fun n => ((ns.number (σ n) (truths P σ x.bodies n)).getD 0)
  have place : ∀ n, ns.number (σ n) (truths P σ x.bodies n) = some (at_ n) := by
    intro n
    obtain ⟨i, e⟩ := inside n
    simp only [at_, e, Option.getD_some]
  let e : Nat → Arc := fun n => ⟨at_ n, at_ (n + 1), x.marks (σ n) (truths P σ x.bodies n) (σ (n + 1))⟩
  refine Empty.sound (cs := x.conds) (e := e) (fun n => rfl) ?_ dead 0 fun m _ => ?_
  · intro c hc
    rcases List.mem_append.mp hc with hc | hc
    · exact fair_met (n := 0) fair (fun m c h => List.mem_append_left _ h) c hc
    · exact body_met same closed (fun _ h => h) (fun m c h => List.mem_append_right _ h) c hc
  · obtain ⟨k, there, mem⟩ := step m _ (place m)
    rw [place] at there
    cases there
    exact mem

theorem Context.runs_onward {c : Context} {σ} (h : c.Runs σ) : ∀ n, σ (n + 1) = σ n ∨ σ (n + 1) ∈ onward c (σ n) :=
  fun n => (h n).imp id mem_onward.mpr

/-- The product in which a behavior that breaks `p` would run. -/
def ConfinedContext.product (c : ConfinedContext) (j : JudgedQ) (p : Form Nat) : Product :=
  ⟨c.strict, (j.about p).reads, p.plain.bodies⟩

/-- Each admitted start is there with every guess by which the formula may fail. -/
def ConfinedContext.begins (c : ConfinedContext) (x : Product) (ns : Nodes) (f : Plain) : Bool :=
  c.base.starts.all fun v => !admitted c.context none v || (vectors x.bodies.length).all fun bs =>
    !(viable (x.values · v) x.bodies bs && !f.value (x.values · v) x.bodies bs) || (ns.number v bs).isSome

/-- Why no fair run is in a product. -/
structure Dead where
  nodes : Nodes
  arcs : List Arc
  empty : Empty

/-- No fair behavior within the constraints breaks `p`. -/
def ConfinedContext.always (c : ConfinedContext) (j : JudgedQ) (p : Form Nat) (d : Dead) : Bool :=
  let x := c.product j p
  c.begins x d.nodes p.plain && decide (x.arcsBy (onward c.context) d.nodes = some d.arcs) && Empty.check x.conds d.empty d.arcs

theorem ConfinedContext.always_sound {c : ConfinedContext} {j p d} (h : c.always j p d = true) :
    ∀ σ, c.context.Behaves σ → c.fairness.Fair σ → (j.about p).Sat σ := by
  classical
  intro σ behaves fair
  simp only [ConfinedContext.always, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨first, arcs⟩, dead⟩ := h
  refine Decidable.byContradiction fun no => ?_
  have same : ∀ i v, (c.product j p).values i v = true ↔ (fun i v => (j.about p).truth i v = .ok true) i v :=
    fun i v => JudgedT.reads_iff
  have closed : ∀ q ∈ (c.product j p).bodies, ∀ r ∈ q.bodies, r ∈ (c.product j p).bodies := fun q hq => Plain.bodies_closed hq
  refine Product.noneBy same closed arcs dead (Context.runs_onward behaves.runs) fair ?_
  have one := List.all_eq_true.mp first _ behaves.raw
  rw [admitted_iff.mpr behaves.admitted, Bool.not_true, Bool.false_or] at one
  have all := List.all_eq_true.mp one _
    (show truths (fun i v => (j.about p).truth i v = .ok true) σ (c.product j p).bodies 0 ∈ _ by
      have := @mem_vectors (truths (fun i v => (j.about p).truth i v = .ok true) σ (c.product j p).bodies 0)
      rwa [show (truths (fun i v => (j.about p).truth i v = .ok true) σ (c.product j p).bodies 0).length =
        (c.product j p).bodies.length by simp [truths]] at this)
  have value := value_truths (n := 0) (σ := σ) same (f := p.plain) (ps := (c.product j p).bodies) fun _ h => h
  rw [viable_truths same closed, value] at all
  have fails : ¬ p.plain.Sat (fun i v => (j.about p).truth i v = .ok true) σ 0 := fun s => no (Form.plain_sat.mp s)
  simpa [fails] using all

/-! ## A property holds -/

/-- What a part about states or steps needs. `all` has every state within the constraints. A target in `all` is asked there. -/
def ConfinedContext.owes (c : ConfinedContext) (j : JudgedQ) (all : Tree) : Duty → Bool
  | .initial p => c.base.starts.all fun v => said (j.now p v)
  | .invariant p => (c.base.starts.all fun v => said (j.now p v)) && all.every fun v => said (j.now p v) &&
      (legal.steps c.base v).all fun w => all.has w || said (j.now p w)
  | .step p => all.every fun v => (legal.steps c.base v).all fun w => w.same v || said (j.over p ⟨v, w⟩)
  | .live _ => false

theorem ConfinedContext.owes_sound {c : ConfinedContext} {j all d} (inside : ∀ v, c.context.Within v → all.Mem v)
    (h : c.owes j all d = true) : c.Owes j d := by
  cases d with
  | initial p => exact fun v hv => said_iff.mp (List.all_eq_true.mp h v hv)
  | invariant p =>
    simp only [ConfinedContext.owes, Bool.and_eq_true] at h
    refine ⟨fun v hv => said_iff.mp (List.all_eq_true.mp h.1 v hv), fun v hv => ?_⟩
    have here := Tree.every_mem h.2 (inside v hv)
    simp only [Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true] at here
    refine ⟨said_iff.mp here.1, fun w hw => ?_⟩
    rcases here.2 w (mem_steps_iff.mpr hw) with known | yes
    · have there := Tree.every_mem h.2 (Tree.mem_of_has known)
      simp only [Bool.and_eq_true] at there
      exact said_iff.mp there.1
    · exact said_iff.mp yes
  | step p =>
    intro v hv w hw no
    have here := List.all_eq_true.mp (Tree.every_mem h (inside v hv)) w (mem_steps_iff.mpr hw)
    rcases Bool.or_eq_true _ _ |>.mp here with same | yes
    · exact absurd (same_iff.mp same) no
    · exact said_iff.mp yes
  | live p => cases h

/-- Every part, with a proof for each that is about the whole behavior. None is left over on either side. -/
def ConfinedContext.owesAll (c : ConfinedContext) (j : JudgedQ) (all : Tree) : List Duty → List Dead → Bool
  | [], [] => true
  | [], _ :: _ => false
  | d :: ds, xs => match d with
    | .live p => match xs with
      | [] => false
      | x :: xs => all.every (j.answered p) && c.always j p x && c.owesAll j all ds xs
    | d => c.owes j all d && c.owesAll j all ds xs

theorem ConfinedContext.owesAll_sound {c : ConfinedContext} {j all} (inside : ∀ v, c.context.Within v → all.Mem v) :
    ∀ {ds xs}, c.owesAll j all ds xs = true → ∀ d ∈ ds, c.Owes j d
  | [], _, _, _, m => by cases m
  | d :: ds, xs, h, x, m => by
    unfold ConfinedContext.owesAll at h
    split at h
    · split at h
      · cases h
      · simp only [Bool.and_eq_true] at h
        rcases List.mem_cons.mp m with rfl | m
        · exact ⟨fun v hv => JudgedQ.answered_iff.mp (Tree.every_mem h.1.1 (inside v hv)), ConfinedContext.always_sound h.1.2⟩
        · exact owesAll_sound inside h.2 x m
    · simp only [Bool.and_eq_true] at h
      rcases List.mem_cons.mp m with rfl | m
      · exact ConfinedContext.owes_sound inside h.1
      · exact owesAll_sound inside h.2 x m

/-- What a search gives for a property that holds: how a fair behavior goes on from each state, and why none breaks a part. -/
structure KeptQ where
  ways : Map Way
  dead : List Dead

/-- Everything that a proof must pass for the property at a place, but for what is about the states alone. -/
def provesQ (c : ConfinedContext) (k : Occurrence) (all : Tree) (p : KeptQ) : Bool :=
  match c.at_ k with
  | none => false
  | some j => c.base.starts.any (admitted c.context none) && all.every c.fairness.answered && closesQ c all p.ways &&
      c.owesAll j all j.duties p.dead

theorem provesQ_sound {c : ConfinedContext} {k all p} (inside : ∀ v, c.context.Within v → all.Mem v)
    (h : provesQ c k all p = true) : ∃ j ∈ c.judged, j.at_ = k ∧ c.Holds j := by
  unfold provesQ at h
  split at h
  · cases h
  · rename_i j e
    simp only [Bool.and_eq_true, List.any_eq_true] at h
    obtain ⟨⟨⟨⟨v, hv, ok⟩, answers⟩, closed⟩, owed⟩ := h
    obtain ⟨mem, place⟩ := ConfinedContext.at_some e
    exact ⟨j, mem, place, ⟨v, hv, admitted_iff.mp ok⟩,
      fun v r => Fairness.answered_iff.mp (Tree.every_mem answers (inside v r)),
      fun v r => closesQ_sound closed v (inside v r), ConfinedContext.owesAll_sound inside owed⟩

/-- **Safe, and one more property holds.** `older` is the proof of the states, the steps and the refinements as it is. Start with
`safeQ_nil`, and add the properties one by one. -/
theorem holdsQ {g m scope c ks k all p} (bound : BoundQ g m scope c) (older : SafeQ g m scope ks)
    (inside : ∀ v, c.context.Within v → all.Mem v) (h : provesQ c k all p = true) : SafeQ g m scope (k :: ks) := by
  obtain ⟨d, b, safe, holds⟩ := older
  cases Except.ok.inj (bound.1.symm.trans b.1)
  refine ⟨c, bound, safe, fun i mem => ?_⟩
  rcases List.mem_cons.mp mem with rfl | mem
  · exact provesQ_sound inside h
  · exact holds i mem

/-- The same from the start, for a model without step properties and requests. -/
theorem closedQ {g m scope c k all p} (bound : BoundQ g m scope c)
    (free : c.refined.steps.properties = [] ∧ c.refined.refined = []) (first : startsC c.context all = true)
    (body : CleanC c.context all all) (h : provesQ c k all p = true) : SafeQ g m scope [k] := by
  refine holdsQ bound ((safeQ_nil bound).mpr ?_) (insideC first body) h
  refine safeR_of_safeS (boundR_of_boundQ bound) ⟨_, boundS_of_boundR (boundR_of_boundQ bound), ?_⟩ (by simp [free.2])
  exact (StepContext.safe_nil free.1).mpr (closedC first body)

/-! ## No fair behavior goes on from a state -/

/-- No fair behavior goes on from the last state of an admitted trace, last state first. -/
def stopsQ (c : ConfinedContext) (tr : List V) (d : Dead) : Bool :=
  let x : Product := ⟨c.strict, fun _ _ => false, []⟩
  legal c.base tr && c.context.passes tr && (tr.head?.any fun v => (d.nodes.number v []).isSome) &&
    decide (x.arcsBy (onward c.context) d.nodes = some d.arcs) && Empty.check x.conds d.empty d.arcs

/-- So no property holds of the model, whatever it is about. -/
theorem stopsQ_sound {c : ConfinedContext} {tr d} (h : stopsQ c tr d = true) :
    ∃ v, c.context.Within v ∧ ¬ c.Continues v := by
  simp only [stopsQ, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨path, passes⟩, first⟩, arcs⟩, dead⟩ := h
  cases tr with
  | nil => cases first
  | cons v before =>
    refine ⟨v, path_within (legal_sound path).1 passes, ?_⟩
    rintro ⟨σ, rfl, runs, fair⟩
    exact Product.noneBy (x := ⟨c.strict, fun _ _ => false, []⟩) (P := fun _ _ => False) (fun _ _ => by simp)
      (fun p hp => by simp at hp) arcs dead (Context.runs_onward runs) fair (by simpa [truths] using first)

theorem nothingQ {g m scope c tr d} (bound : BoundQ g m scope c) (h : stopsQ c tr d = true) :
    ∀ scope' k ks, k ∈ ks → ¬ SafeQ g m scope' ks := by
  rintro scope' k ks mem ⟨e, b, _, holds⟩
  cases Except.ok.inj (bound.1.symm.trans b.1)
  obtain ⟨v, inside, stuck⟩ := stopsQ_sound h
  obtain ⟨j, _, _, yes⟩ := holds k mem
  exact unclosedQ inside stuck yes

end F0.V11
