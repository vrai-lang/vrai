import SymStart

/-!
# Safety by a symbolic invariant

`stepCheck` asks five things of every state that the constraints admit and the invariant holds of:

1. the step neither faults nor reaches a gap;
2. the range check and every invariant of the model hold on the state itself;
3. the state is no deadlock: checking is off, a raw successor is found, or `terminal` holds;
4. each successor that the constraints admit satisfies the whole invariant again;
5. each successor that they exclude breaks no invariant of the model.

With step constraints the step returns each successor together with its source, since they judge the two.

`safe` puts it together with `init_sound` and `AroundC`, which binds both to the source. The proof
lists no state, and the initial states occur in it only as an unknown list.
-/

namespace F0.V11.Sym
open SourceSem (Res Gap Failure)

/-! ## The equation for `look` -/

theorem firstIndex_none {f : SourceSem.Pred → Bool} : ∀ {xs i}, (∀ x ∈ xs, f x = false) →
    SourceSem.firstIndex f i xs = none
  | [], _, _ => rfl
  | x :: xs, i, h => by
    unfold SourceSem.firstIndex
    rw [h x List.mem_cons_self]
    exact firstIndex_none fun y m => h y (List.mem_cons_of_mem _ m)

/-- A step that runs through, slots that hold and no deadlock: the state has no failure. -/
theorem look_ok {p : Program} {v ws} (ran : p.transition v = .done ws false)
    (hold : ∀ q ∈ p.slots v, q = .verdict .holds)
    (live : p.deadlock = false ∨ ws ≠ [] ∨
      ∃ t, p.terminal = some t ∧ eval p.prog budget [] (.call t [.lit v]) = .ok (.bool true)) :
    p.look v = .ok (ws, none) := by
  have gaps : (p.slots v).find? SourceSem.isGap = none :=
    List.find?_eq_none.mpr fun q m => by rw [hold q m]; simp [SourceSem.isGap]
  have faults := firstIndex_none (f := (· == .verdict .faults)) (xs := p.slots v) (i := 0)
    fun q m => by rw [hold q m]; rfl
  have fails := firstIndex_none (f := (· == .verdict .fails)) (xs := p.slots v) (i := 0)
    fun q m => by rw [hold q m]; rfl
  unfold Program.look
  rw [ran]
  simp only [gaps, faults, fails, Bool.false_eq_true, ite_false]
  split
  · rename_i none_
    rcases live with h | h | ⟨t, h, _⟩
    · simp [h]
    · cases ws with
      | nil => exact absurd rfl h
      | cons => simp
    · rw [none_] at h; cases h
  · rename_i t some_
    split
    · rfl
    · rename_i dead
      rcases live with h | h | ⟨t', h, e⟩
      · simp [h] at dead
      · cases ws with
        | nil => exact absurd rfl h
        | cons => simp at dead
      · rw [some_] at h
        cases h
        rw [e]; rfl

/-! ## Induction under constraints -/

theorem within_lets {c : Context} {v} (h : c.Within v) : c.lets none v = .ok true :=
  Context.lets_none.trans h.admits

/-- The invariant holds of every state within the constraints. -/
theorem insideI {c : Context} (I : V → Prop) (initial : ∀ v ∈ c.base.starts, Enters c I none v)
    (step : ∀ v, c.lets none v = .ok true → I v →
      ∃ ws, c.base.look v = .ok (ws, none) ∧ ∀ w ∈ ws, Enters c I (some v) w) : ∀ v, c.Within v → I v := by
  have kept : ∀ {f w}, Enters c I f w → c.lets f w = .ok true → I w := by
    intro f w h ok
    rcases h with h | h
    · exact h.2
    · rw [h.1] at ok; cases ok
  intro v h
  induction h with
  | start m ok => exact kept (initial _ m) ok
  | @step v w r m ok ih =>
    obtain ⟨ws, l, k⟩ := step v (within_lets r) ih
    simp only [Program.edges, l, mem_dedup] at m
    exact kept (k w m) ok

/-- Induction over the states that the constraints admit. Without constraints that is all of them,
and `Enters` then leaves only its first case. -/
theorem inductionC {c : Context} (I : V → Prop)
    (real : ∃ v ∈ c.base.starts, c.lets none v = .ok true)
    (initial : ∀ v ∈ c.base.starts, Enters c I none v)
    (step : ∀ v, c.lets none v = .ok true → I v →
      ∃ ws, c.base.look v = .ok (ws, none) ∧ ∀ w ∈ ws, Enters c I (some v) w) : c.Safe := by
  have kept : ∀ {f w}, Enters c I f w → c.lets f w = .ok true → I w := by
    intro f w h ok
    rcases h with h | h
    · exact h.2
    · rw [h.1] at ok; cases ok
  by_cases none_ : c.constraints = []
  · obtain ⟨p, ks⟩ := c
    cases none_
    exact inductionSafe I (fun v m => kept (initial v m) rfl) fun v i =>
      let ⟨ws, l, k⟩ := step v rfl i
      ⟨ws, l, fun w m => kept (k w m) rfl⟩
  · have edge : ∀ {f w}, Enters c I f w → c.Boundary f w :=
      fun h => h.elim (.inl ·.1) .inr
    have after : ∀ v, c.lets none v = .ok true → I v → ∀ w ∈ c.base.edges v, Enters c I (some v) w := by
      intro v ok i w m
      obtain ⟨ws, l, k⟩ := step v ok i
      simp only [Program.edges, l, mem_dedup] at m
      exact k w m
    have inside := insideI I initial step
    rw [Context.filtered none_]
    refine ⟨real, fun v m => edge (initial v m), fun v h => ⟨?_, fun w m =>
      edge (after v (within_lets h) (inside v h) w m)⟩⟩
    obtain ⟨ws, l, _⟩ := step v (within_lets h) (inside v h)
    simp only [Program.diagnostic, l]

/-! ## The step -/

/-- Why a state is no deadlock. -/
inductive Live where
  /-- This path gives a successor, admitted or not. -/
  | pick (path : List Pick)
  /-- `terminal` holds. -/
  | terminal (w : Why)

/-- Why the source state has one of the things that it owes by itself, in one of its cases. -/
inductive Own where
  /-- It is within its type, for item 2. -/
  | range (t : Case Unit)
  /-- Item 3. It is not read if the model does not check deadlock. -/
  | live (t : Case Live)
  /-- An invariant of the model holds, for item 2. -/
  | inv (w : Why)

structure StepCert where
  frames : List Frame
  /-- Items 1, 4 and 5. -/
  run : Cert Landing
  /-- What fills the holes of `run`. -/
  subs : Subs Landing := []
  /-- Items 2 and 3, for the action `duties`. -/
  own : Cert (Case Own)
  ownSubs : Subs (Case Own) := []

/-- Cell `n` is the quotient of the first form by its divisor, rounded down, the next cell that of the second, and
so on. -/
def quotFacts : Nat → List (Int × Atom) → List Atom
  | _, [] => []
  | n, (d, a) :: as => (Atom.mk 0 [(d, n)]).sub a :: a.sub ⟨d - 1, [(d, n)]⟩ :: quotFacts (n + 1) as

def Cube.quoted (c : Cube) (as : List (Int × Atom)) : Cube :=
  ⟨c.doms ++ as.map fun _ => .int, quotFacts c.doms.length as ++ c.facts⟩

/-- The cells of the hint, and one for each quotient. Every integer has one by every positive divisor, so these
cells assume nothing. -/
def Hint.room (h : Hint) : Cube :=
  match h.quots with
  | [] => h.cube
  | as => if h.cube.wf && (h.shape.wf h.cube && as.all fun a => ile 1 a.1 && h.cube.terms a.2.ts) then
      h.cube.quoted as else h.cube

/-- An arbitrary state of the invariant. The hypotheses are the constraints and then the predicates
of the hint, all on that state. -/
def source (c : Context) (h : Hint) : Ctx :=
  ⟨h.room, (limits c ++ h.preds).map fun a => testHyp a.1 a.2 true h.shape⟩

/-- When a direct return runs without fault or gap, it has exactly one result.
The separate step check must still establish that premise. -/
def returns (p : Program) : Bool := nth p.prog.acts p.next matches some (.ret _)

theorem returns_nonempty {p : Program} {v ws} (h : returns p = true)
    (step : p.transition v = .done ws false) : ws ≠ [] := by
  unfold returns at h
  split at h <;> try contradiction
  rename_i e body
  change rnCall p.prog (interp p.prog (budget - 1)) [] p.next [.lit v] = _ at step
  unfold rnCall at step
  rw [body] at step
  change Run.after (eval p.prog (budget - 2) [v] e) (fun w => .done [w] false) = _ at step
  cases r : eval p.prog (budget - 2) [v] e <;> rw [r] at step <;> cases step
  simp

def alive (c : Context) (h : Hint) (frames : List Frame) (s : Sv) (x : Ctx) : Live → Bool
  | .pick ps => (ps.isEmpty && returns c.base) ||
      (follow c.base.prog x.cube deep [] budget [s] (.call c.base.next [.var 0]) ps).isSome
  | .terminal w => match c.base.terminal with
    | some f => w.check (tables c.base.prog h) frames x .model f true s
    | none => false

/-- What the source state owes by itself, by number: its range, a way on, and then the invariants of the model. This
action returns the state once for each, with the number, so that each can go into a piece of its own. -/
def duties (c : Context) : Act :=
  .arms ((List.range (c.base.invariants.length + 2)).map fun i => .ret (.con i [.var 0]))

def ownsOne (c : Context) (h : Hint) (frames : List Frame) (s : Sv) (i : Nat) (x : Ctx) (o : Own) : Bool :=
  let T := tables c.base.prog h
  match i, o with
  | 0, .range t => inRange T c.base x s t
  | 1, .live t => !c.base.deadlock || Case.check T (alive c h frames s) deep x t
  | i + 2, .inv w => match nth c.base.invariants i with
    | some f => w.check T frames x .model f true s
    | none => false
  | _, _ => false

def owns (c : Context) (h : Hint) (frames : List Frame) (x : Ctx) (s : Sv) (t : Case Own) : Bool :=
  match s.fields x.cube with
  | some (i, [s]) => Case.check (tables c.base.prog h) (ownsOne c h frames s i) deep x t
  | _ => false

/-- The source state by itself, in pieces like the step. -/
def stepOwn (c : Context) (h : Hint) (t : StepCert) (a b p q : Nat) : Bool :=
  let T := tables c.base.prog h
  check T (owns c h t.frames) (filled T (owns c h t.frames) t.ownSubs a b p q) deep (source c h) [] budget [h.shape]
    (duties c) t.own

theorem stepOwn_groups {c h t a b d p q} (l : stepOwn c h t a b p q = true) (r : stepOwn c h t b d p q = true) :
    stepOwn c h t a d p q = true := check_meet groups_join l r

theorem stepOwn_parts {c h t a b p q r} (l : stepOwn c h t a b p q = true) (m : stepOwn c h t a b q r = true) :
    stepOwn c h t a b p r = true := check_meet parts_join l m

/-- The step, with each successor `w` of `v` returned as the pair of `v` and `w`. -/
def paired (next : Nat) : Act := .bind (.call next [.var 0]) (.ret (.con 0 [.var 1, .var 0]))

/-- What is followed for the successors: the step, or under step constraints the step with its source. -/
def stepAct (c : Context) : Act := if c.steps.isEmpty then .call c.base.next [.var 0] else paired c.base.next
def stepFuel (c : Context) : Nat := if c.steps.isEmpty then budget else budget + 1
def stepGoal (c : Context) (h : Hint) (frames : List Frame) : Ctx → Sv → Landing → Bool :=
  if c.steps.isEmpty then lands c h frames else landsFrom c h frames

/-- Its successors. Of the certificates that fill the holes, the parts from `p` to `q` of the groups
from `a` to `b` are checked. -/
def stepRun (c : Context) (h : Hint) (t : StepCert) (a b p q : Nat) : Bool :=
  let T := tables c.base.prog h
  check T (stepGoal c h t.frames) (filled T (stepGoal c h t.frames) t.subs a b p q) deep (source c h) []
    (stepFuel c) [h.shape] (stepAct c) t.run

theorem stepRun_groups {c h t a b d p q} (l : stepRun c h t a b p q = true) (r : stepRun c h t b d p q = true) :
    stepRun c h t a d p q = true := check_meet groups_join l r

theorem stepRun_parts {c h t a b p q r} (l : stepRun c h t a b p q = true) (m : stepRun c h t a b q r = true) :
    stepRun c h t a b p r = true := check_meet parts_join l m

def stepCheck (c : Context) (h : Hint) (t : StepCert) : Bool :=
  decided (tables c.base.prog h) t.frames 0 t.frames.length && (t.frames.all (Frame.placed h) &&
    (stepOwn c h t 0 t.ownSubs.length 0 (longest t.ownSubs) && stepRun c h t 0 t.subs.length 0 (longest t.subs)))

theorem stepCheck_of {c h t k n m n' m'} (all : decided (tables c.base.prog h) t.frames 0 k = true)
    (own : stepOwn c h t 0 n' 0 m' = true) (run : stepRun c h t 0 n 0 m = true)
    (sizes : (Nat.beq t.frames.length k && (Nat.beq t.ownSubs.length n' &&
      (Nat.beq (longest t.ownSubs) m' && (Nat.beq t.subs.length n && (Nat.beq (longest t.subs) m &&
        t.frames.all (Frame.placed h)))))) = true) :
    stepCheck c h t = true := by
  simp only [Bool.and_eq_true] at sizes
  obtain ⟨f, a, b, d, e, within⟩ := sizes
  cases Nat.eq_of_beq_eq_true f
  cases Nat.eq_of_beq_eq_true a
  cases Nat.eq_of_beq_eq_true b
  cases Nat.eq_of_beq_eq_true d
  cases Nat.eq_of_beq_eq_true e
  simp only [stepCheck, Bool.and_eq_true]
  exact ⟨all, within, own, run⟩

/-- The step does not mention the starts. -/
theorem stepCheck_starts {c h t raw} : stepCheck (Loads.startAt c raw) h t = stepCheck c h t := rfl

theorem quotFacts_hold {ρ : Nat → V} : ∀ {as : List (Int × Atom)} {n}, (∀ a ∈ as, 1 ≤ a.1) →
    (∀ j a, nth as j = some a → num (ρ (n + j)) = a.2.eval ρ / a.1) → ∀ f ∈ quotFacts n as, f.Holds ρ
  | [], _, _, _, _, m => by cases m
  | (d, a) :: as, n, pos, h, f, m => by
    have q := h 0 _ rfl
    rw [Nat.add_zero] at q
    have pos' : 1 ≤ d := pos _ List.mem_cons_self
    have whole := Int.mul_ediv_add_emod (a.eval ρ) d
    have low := Int.emod_nonneg (a.eval ρ) (show d ≠ 0 by omega)
    have high := Int.emod_lt_of_pos (a.eval ρ) (show 0 < d by omega)
    simp only at q
    rw [← q] at whole
    simp only [quotFacts, List.mem_cons] at m
    rcases m with rfl | rfl | m
    · simp only [Atom.Holds, sub_eval, show (Atom.mk 0 [(d, n)]).eval ρ = d * num (ρ n) by simp [Atom.eval, tsum]]
      omega
    · simp only [Atom.Holds, sub_eval,
        show (Atom.mk (d - 1) [(d, n)]).eval ρ = d - 1 + d * num (ρ n) by simp [Atom.eval, tsum]]
      omega
    · exact quotFacts_hold (n := n + 1) (fun a m => pos a (List.mem_cons_of_mem _ m))
        (fun j b e => by rw [Nat.add_right_comm]; exact h (j + 1) b e) f m

theorem fill_ints {α} {f : α → Int} : ∀ {as : List α}, Fill (as.map fun _ => .int) (as.map fun a => .int (f a))
  | [] => .nil
  | _ :: as => .int (fill_ints (as := as))

/-- Every assignment of the hint's cells goes on to one with the quotients, and the state stays the same. -/
theorem room_sat {h : Hint} {ρ} (sat : h.cube.Sat ρ) :
    ∃ ρ', h.room.Sat ρ' ∧ h.shape.inst ρ' = h.shape.inst ρ := by
  unfold Hint.room
  split
  · exact ⟨ρ, sat, rfl⟩
  · split
    · rename_i ok
      simp only [Bool.and_eq_true, List.all_eq_true, ile_iff] at ok
      obtain ⟨wf, shape, terms⟩ := ok
      let ws := h.quots.map fun a => V.int (a.2.eval ρ / a.1)
      have more := sat_add sat wf (fill_ints (f := fun a : Int × Atom => a.2.eval ρ / a.1) (as := h.quots))
      refine ⟨extend ρ h.cube.doms.length ws, ⟨more.1, fun f m => ?_⟩, same_inst same_extend shape⟩
      rcases List.mem_append.mp m with m | m
      · refine quotFacts_hold (fun a m => (terms a m).1) (fun j a e => ?_) f m
        have here : extend ρ h.cube.doms.length ws (h.cube.doms.length + j) = .int (a.2.eval ρ / a.1) :=
          extend_at (by rw [show ws = _ from rfl, nth_map, e]; rfl)
        rw [here]
        have same := same_tsum (same_extend (c := h.cube) (ρ := ρ) (ws := ws)) (terms a (nth_mem e)).2
        simp only [num, Atom.eval, same]
      · exact more.2 f m
    · exact ⟨ρ, sat, rfl⟩

theorem source_valid {c : Context} {h : Hint} {ρ} (sat : h.room.Sat ρ)
    (ok : c.lets none (h.shape.inst ρ) = .ok true)
    (preds : ∀ a ∈ h.preds, Tests (tables c.base.prog h) a.1 a.2 true (h.shape.inst ρ)) :
    (source c h).Valid (tables c.base.prog h) ρ := by
  refine ⟨sat, fun g m => ?_⟩
  simp only [source, List.mem_map, List.mem_append] at m
  obtain ⟨a, m, rfl⟩ := m
  rw [testHyp_iff]
  rcases m with m | m
  · simp only [limits, native, List.mem_map] at m
    obtain ⟨_, ⟨k, m, rfl⟩, rfl⟩ := m
    exact tests_of_admits (T := tables c.base.prog h) rfl (Context.lets_none.symm.trans ok) k m
  · exact preds a m

theorem transition_var {p : Program} {v} :
    p.transition v = run p.prog budget [v] (.call p.next [.var 0]) := by
  unfold Program.transition
  rw [show budget = budget - 2 + 2 from rfl]
  rfl

/-- The source state has the thing with this number. -/
def Owed (c : Context) (h : Hint) (v : V) : Nat → Prop
  | 0 => c.base.bounded = true → within c.base.prog.defs typeDepth c.base.state v = .ok true
  | 1 => ∀ ws, c.base.transition v = .done ws false → c.base.deadlock = false ∨ ws ≠ [] ∨
      ∃ t, c.base.terminal = some t ∧ eval c.base.prog budget [] (.call t [.lit v]) = .ok (.bool true)
  | i + 2 => ∀ f, nth c.base.invariants i = some f → Tests (tables c.base.prog h) .model f true v

theorem owns_sound {c : Context} {h : Hint} {frames}
    (all : ∀ r ∈ frames, Frame.decides (tables c.base.prog h) r = true) :
    GoalSound (tables c.base.prog h) (owns c h frames) fun w => ∀ i v, w = .con i [v] → Owed c h v i := by
  intro x s t ρ v ok i w e
  unfold owns at ok
  split at ok <;> try contradiction
  rename_i j s' k
  have shape := fields_sound v.sat k
  rw [e] at shape
  injection shape with ij one
  injection one with one _
  subst ij one
  refine case_sound (P := Owed c h (s'.inst ρ) i) (fun y o v ok => ?_) v ok
  unfold ownsOne at ok
  split at ok
  · exact inRange_sound v ok
  · intro ws step
    cases d : c.base.deadlock with
    | false => exact .inl rfl
    | true =>
      simp only [d, Bool.not_true, Bool.false_or] at ok
      refine .inr (case_sound (fun y l v ok => ?_) v ok)
      cases l with
      | pick ps =>
        simp only [alive, Bool.or_eq_true, Bool.and_eq_true] at ok
        rcases ok with direct | ok
        · exact .inl (returns_nonempty direct.2 step)
        obtain ⟨r, f⟩ := Option.isSome_iff_exists.mp ok
        obtain ⟨w, m, _⟩ := follow_sound (p := c.base.prog) v.sat f ws false (transition_var.symm.trans step)
        exact .inl (List.ne_nil_of_mem m)
      | terminal w =>
        simp only [alive] at ok
        split at ok
        · rename_i f e
          have holds := why_sound all v ok
          unfold Tests at holds
          exact .inr ⟨f, e, holds⟩
        · cases ok
  · split at ok <;> try contradiction
    rename_i f e
    intro f' e'
    cases e.symm.trans e'
    exact why_sound all v ok
  · cases ok

theorem runs_each {f : Act → Run} {g : Nat → Act} {v : Nat → V} (h : ∀ i, f (g i) = .done [v i] false) :
    ∀ ks : List Nat, runs f (ks.map g) = .done (ks.map v) false
  | [] => rfl
  | k :: ks => by simp only [List.map_cons, runs, h, runs_each h ks]; rfl

theorem duties_run {c : Context} {p : Prog} {v} : run p budget [v] (duties c) =
    .done ((List.range (c.base.invariants.length + 2)).map fun i => .con i [v]) false :=
  runs_each (f := (interp p (budget - 1)).rn [v]) (fun _ => rfl) _

/-- Together they are all that a state owes, if the step runs through. -/
theorem owed_stands {c : Context} {h : Hint} {v ws}
    (all : ∀ i < c.base.invariants.length + 2, Owed c h v i) (step : c.base.transition v = .done ws false) :
    c.base.look v = .ok (ws, none) :=
  look_ok step (slots_hold (T := tables c.base.prog h) rfl (all 0 (by omega)) fun f m => by
    obtain ⟨i, le, e⟩ := List.getElem_of_mem m
    exact all (i + 2) (by omega) f (by rw [nth_get, List.getElem?_eq_getElem le, e])) (all 1 (by omega) ws step)

theorem runs_pairs {f : V → Run} {g : V → V} (one : ∀ w, f w = .done [g w] false) :
    ∀ {ws}, runs f ws = .done (ws.map g) false
  | [] => rfl
  | w :: ws => by simp only [runs, one, runs_pairs one, Run.join, List.map_cons, Bool.or_false]; rfl

theorem paired_run {p : Program} {v ws f} (h : p.transition v = .done ws f) :
    run p.prog (budget + 1) [v] (paired p.next) = .done (ws.map fun w => .con 0 [v, w]) f := by
  have one : ∀ w, run p.prog budget [w, v] (.ret (.con 0 [.var 1, .var 0])) = .done [.con 0 [v, w]] false := by
    intro w
    rw [show budget = budget - 3 + 3 from rfl]
    rfl
  rw [transition_var] at h
  change rnBind (run p.prog budget) [v] _ (run p.prog budget [v] (.call p.next [.var 0])) = _
  rw [h]
  simp only [rnBind, runs_pairs one, Run.join, List.nil_append, Bool.or_false]

/-- An accepted step runs through, and each successor enters the invariant or is excluded. -/
theorem stepRun_sound {c : Context} {h : Hint} {t : StepCert} {ρ}
    (all : Framed (tables c.base.prog h) h t.frames)
    (valid : (source c h).Valid (tables c.base.prog h) ρ)
    (ok : stepRun c h t 0 t.subs.length 0 (longest t.subs) = true) :
    ∃ ws, c.base.transition (h.shape.inst ρ) = .done ws false ∧
      ∀ w ∈ ws, Enters c (h.Inv (tables c.base.prog h)) (some (h.shape.inst ρ)) w := by
  by_cases stepless : c.steps.isEmpty
  · simp only [stepRun, stepGoal, stepFuel, stepAct, stepless, ite_true] at ok
    obtain ⟨ws, ran, each⟩ := filled_sound (lands_sound (from_ := some (h.shape.inst ρ))
      (Context.lets_stepless (List.isEmpty_iff.mp stepless) _) all) valid ok
    exact ⟨ws, transition_var.trans ran, each⟩
  · simp only [stepRun, stepGoal, stepFuel, stepAct, stepless, Bool.false_eq_true, ite_false] at ok
    obtain ⟨us, ran, each⟩ := filled_sound (landsFrom_sound fun r m => (all r m).1) valid ok
    cases r : c.base.transition (h.shape.inst ρ) with
    | gap g =>
      have : run c.base.prog (budget + 1) [h.shape.inst ρ] (paired c.base.next) = .gap g := by
        rw [transition_var] at r
        change rnBind (run c.base.prog budget) _ _ (run c.base.prog budget _ (.call c.base.next [.var 0])) = _
        rw [r]
        rfl
      cases this.symm.trans ran
    | done ws f =>
      have same := (paired_run r).symm.trans ran
      injection same with same clean
      subst same clean
      refine ⟨ws, rfl, fun w m => ?_⟩
      obtain ⟨i, v', w', e, enters⟩ := each _ (List.mem_map_of_mem m)
      cases e
      exact enters

theorem step_sound {c : Context} {h : Hint} {t} (ok : stepCheck c h t = true) {v}
    (inside : c.lets none v = .ok true) (inv : h.Inv (tables c.base.prog h) v) :
    ∃ ws, c.base.look v = .ok (ws, none) ∧
      ∀ w ∈ ws, Enters c (h.Inv (tables c.base.prog h)) (some v) w := by
  obtain ⟨⟨_, sat, rfl⟩, preds⟩ := inv
  obtain ⟨ρ, sat, same⟩ := room_sat sat
  rw [← same] at inside preds ⊢
  simp only [stepCheck, Bool.and_eq_true] at ok
  obtain ⟨all, within, own, body⟩ := ok
  have all := framed_all all within
  have valid := source_valid sat inside preds
  obtain ⟨ws, step, each⟩ := stepRun_sound all valid body
  obtain ⟨vs, ret, owed⟩ := filled_sound (owns_sound fun r m => (all r m).1) valid own
  cases duties_run.symm.trans ret
  exact ⟨ws, owed_stands (fun i le => owed _ (List.mem_map_of_mem (List.mem_range.mpr le)) i _ rfl) step, each⟩

/-! ## The theorem -/

theorem meets_starts {p : Program} {s vs} : ∀ ks : List Constraint,
    Program.meets { p with starts := s } vs ks = p.meets vs ks
  | [] => rfl
  | k :: ks => by simp only [Program.meets, meets_starts ks]; rfl

theorem lets_starts {c : Context} {raw f w} : (Loads.startAt c raw).lets f w = c.lets f w := by
  obtain ⟨p, ks⟩ := c
  simp only [Loads.startAt, Context.lets, Program.admits, meets_starts]
  rfl

theorem enters_starts {c : Context} {I raw f w} (h : Enters c I f w) :
    Enters (Loads.startAt c raw) I f w := by
  unfold Enters
  rw [lets_starts]
  exact h

/-- The starts by themselves, bound to the source: there is one, and each of them enters the invariant or is
excluded. None of them is listed. -/
theorem begun {g m scope i} {c : Context} (h : Hint) {frames cert pick subs}
    (around : Loads.AroundC g m c i) (same : c.base.scope = scope)
    (starts : startCheck c h i frames cert pick subs = true) :
    ∃ raw, BoundC g m scope (Loads.startAt c raw) ∧ raw ≠ [] ∧
      ∀ v ∈ raw, Enters c (h.Inv (tables c.base.prog h)) none v :=
  let ⟨raw, ran, nonempty, initial, _⟩ := init_sound starts
  ⟨raw, Loads.boundC around ran nonempty same, nonempty, initial⟩

/-- The same with what the induction shows on the way: the run of `init` that the starts come from, and the invariant holds of every state within the
constraints. A proof of `SafeC` does not say so. -/
theorem covers {g m scope i} {c : Context} (h : Hint) {frames cert pick subs t}
    (around : Loads.AroundC g m c i) (same : c.base.scope = scope)
    (starts : startCheck c h i frames cert pick subs = true) (body : stepCheck c h t = true) :
    ∃ raw, Loads.initial c.base.prog i = .done raw false ∧ raw ≠ [] ∧
      BoundC g m scope (Loads.startAt c raw) ∧ (Loads.startAt c raw).Safe ∧ ∀ v, (Loads.startAt c raw).Within v → h.Inv (tables c.base.prog h) v := by
  obtain ⟨raw, ran, some, initial, v, m, ok⟩ := init_sound starts
  have first : ∀ w ∈ (Loads.startAt c raw).base.starts,
      Enters (Loads.startAt c raw) (h.Inv (tables c.base.prog h)) none w :=
    fun w m => enters_starts (initial w (mem_compact.mp m))
  have step := fun w (inside : (Loads.startAt c raw).lets none w = .ok true) (inv : h.Inv (tables c.base.prog h) w) =>
    step_sound (stepCheck_starts.trans body) inside inv
  exact ⟨raw, ran, some, Loads.boundC around ran some same,
    inductionC _ ⟨v, mem_compact.mpr m, lets_starts.trans ok⟩ first step, insideI _ first step⟩

/-- The model is safe within its constraints and the stated scope. `h`, `frames`, `cert`, `pick` and
`t` are untrusted. The starts of `c` are a placeholder. -/
theorem safe {g m scope i} {c : Context} (h : Hint) {frames cert pick subs t}
    (around : Loads.AroundC g m c i) (same : c.base.scope = scope)
    (starts : startCheck c h i frames cert pick subs = true) (body : stepCheck c h t = true) :
    SafeC g m scope := by
  obtain ⟨raw, _, _, bound, safe, _⟩ := covers h around same starts body
  exact ⟨_, bound, safe⟩

end F0.V11.Sym
