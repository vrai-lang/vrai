import SymStart

/-!
# Safety by a symbolic invariant

`stepCheck` asks five things of every state that the constraints admit and the invariant holds of:

1. the step neither faults nor reaches a gap;
2. the range check and every invariant of the model hold on the state itself;
3. the state is no deadlock: checking is off, a raw successor is found, or `terminal` holds;
4. each successor that the constraints admit satisfies the whole invariant again;
5. each successor that they exclude breaks no invariant of the model.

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
    have inside : ∀ v, c.Within v → I v := by
      intro v h
      induction h with
      | start m ok => exact kept (initial _ m) ok
      | step r m ok ih => exact kept (after _ (within_lets r) ih _ m) ok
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

structure StepCert where
  frames : List Frame
  /-- Items 1, 4 and 5. -/
  run : Cert Landing
  /-- What fills the holes of `run`. -/
  subs : List (Cert Landing) := []
  /-- Item 2. -/
  range : Case Unit
  invs : List Why
  /-- Item 3. It is not read if the model does not check deadlock. -/
  live : Case Live

/-- An arbitrary state of the invariant. The hypotheses are the constraints and then the predicates
of the hint, all on that state. -/
def source (c : Context) (h : Hint) : Ctx :=
  ⟨h.cube, (limits c ++ h.preds).map fun a => testHyp a.1 a.2 true h.shape⟩

def alive (c : Context) (h : Hint) (frames : List Frame) (x : Ctx) : Live → Bool
  | .pick ps => (follow c.base.prog x.cube deep [] budget [h.shape] (.call c.base.next [.var 0]) ps).isSome
  | .terminal w => match c.base.terminal with
    | some f => w.check (tables c.base.prog h) frames x .model f true h.shape
    | none => false

/-- The source state by itself: items 2 and 3, and the frames. -/
def stepRest (c : Context) (h : Hint) (t : StepCert) : Bool :=
  let T := tables c.base.prog h
  let x := source c h
  c.steps.isEmpty && (t.frames.all (Frame.decides T) &&
    (inRange T c.base x h.shape t.range &&
      (allTrue T t.frames x h.shape (native c.base.invariants) t.invs &&
        (!c.base.deadlock || Case.check T (alive c h t.frames) deep x t.live))))

/-- Its successors. The certificates that fill holes `a` to `b` are checked, and `stepRun_join` puts such
pieces together. -/
def stepRun (c : Context) (h : Hint) (t : StepCert) (a b : Nat) : Bool :=
  let T := tables c.base.prog h
  check T (lands c h t.frames) (filled T (lands c h t.frames) t.subs a b) deep (source c h) [] budget [h.shape]
    (.call c.base.next [.var 0]) t.run

theorem stepRun_join {c h t a b d} (l : stepRun c h t a b = true) (r : stepRun c h t b d = true) :
    stepRun c h t a d = true := check_meet filled_meet l r

def stepCheck (c : Context) (h : Hint) (t : StepCert) : Bool :=
  stepRest c h t && stepRun c h t 0 t.subs.length

theorem stepCheck_of {c h t n} (rest : stepRest c h t = true) (run : stepRun c h t 0 n = true)
    (len : Nat.beq t.subs.length n = true) : stepCheck c h t = true := by
  cases Nat.eq_of_beq_eq_true len
  exact (Bool.and_eq_true _ _).mpr ⟨rest, run⟩

/-- The step does not mention the starts. -/
theorem stepCheck_starts {c h t raw} : stepCheck (Loads.startAt c raw) h t = stepCheck c h t := rfl

theorem source_valid {c : Context} {h : Hint} {ρ} (sat : h.cube.Sat ρ)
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
  rw [show budget = 1022 + 2 from rfl]
  rfl

theorem step_sound {c : Context} {h : Hint} {t} (ok : stepCheck c h t = true) {v}
    (inside : c.lets none v = .ok true) (inv : h.Inv (tables c.base.prog h) v) :
    ∃ ws, c.base.look v = .ok (ws, none) ∧
      ∀ w ∈ ws, Enters c (h.Inv (tables c.base.prog h)) (some v) w := by
  obtain ⟨⟨ρ, sat, rfl⟩, preds⟩ := inv
  simp only [stepCheck, stepRest, Bool.and_eq_true, List.all_eq_true, List.isEmpty_iff] at ok
  obtain ⟨⟨stepless, all, range, invs, live⟩, body⟩ := ok
  have valid := source_valid sat inside preds
  obtain ⟨ws, ran, each⟩ := filled_sound (lands_sound (from_ := some (h.shape.inst ρ)) stepless all)
    ⟨rfl, Nat.le_refl _⟩ valid body
  have step : c.base.transition (h.shape.inst ρ) = .done ws false :=
    (transition_var (p := c.base) (v := h.shape.inst ρ)).trans ran
  refine ⟨ws, look_ok step ?_ ?_, each⟩
  · exact slots_hold (T := tables c.base.prog h) rfl (inRange_sound valid range)
      (of_native (allTrue_sound all valid invs))
  · cases d : c.base.deadlock with
    | false => exact .inl rfl
    | true =>
      simp only [d, Bool.not_true, Bool.false_or] at live
      refine .inr (case_sound (fun y l v ok => ?_) valid live)
      cases l with
      | pick ps =>
        obtain ⟨r, f⟩ := Option.isSome_iff_exists.mp ok
        obtain ⟨w, m, _⟩ := follow_sound (p := c.base.prog) v.sat f ws false ran
        exact .inl (List.ne_nil_of_mem m)
      | terminal w =>
        simp only [alive] at ok
        split at ok
        · rename_i f e
          have holds := why_sound all v ok
          unfold Tests at holds
          exact .inr ⟨f, e, holds⟩
        · cases ok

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

/-- The model is safe within its constraints and the stated scope. `h`, `frames`, `cert`, `pick` and
`t` are untrusted. The starts of `c` are a placeholder. -/
theorem safe {g m scope i} {c : Context} (h : Hint) {frames cert pick subs t}
    (around : Loads.AroundC g m c i) (same : c.base.scope = scope)
    (starts : startCheck c h i frames cert pick subs = true) (body : stepCheck c h t = true) :
    SafeC g m scope := by
  obtain ⟨raw, ran, some, initial, v, m, ok⟩ := init_sound starts
  refine ⟨_, Loads.boundC around ran some same, inductionC (h.Inv (tables c.base.prog h))
    ⟨v, mem_compact.mpr m, lets_starts.trans ok⟩
    (fun w m => enters_starts (initial w (mem_compact.mp m))) fun w inside inv => ?_⟩
  exact step_sound (stepCheck_starts.trans body) inside inv

end F0.V11.Sym
