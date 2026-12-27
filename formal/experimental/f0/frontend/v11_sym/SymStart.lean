import SymCert
import V11Load

/-!
# Where a state may go, and symbolic starts

A `Hint` is an untrusted invariant: a skeleton with its cube, and predicates by table and place.
`tables` binds the table `.model` to the program under proof and `.hint` to the hint's own program,
so a hint cannot change the model. `Enters` is what induction asks of a start or successor: the
constraints admit it and it satisfies the invariant, or they exclude it and it breaks no invariant
of the model.

`init_sound` is about every run of `init`, without listing one. The certificate covers every branch,
with no hypothesis in scope at the start. `pick` follows one path to show that some start is
admitted. A path alone says nothing about the other branches.
-/

namespace F0.V11.Sym
open SourceSem (Res Gap)

structure Hint where
  shape : Sv
  cube : Cube
  q : Prog
  /-- Native and external predicates. A place means nothing without its table. -/
  preds : List (Table × Nat)
  /-- What the step properties run on. `Sym.safeS` asks that it is the table which the source gives. -/
  steps : Prog := ⟨[], [], []⟩
  /-- Forms over the cells, each with a positive divisor. The quotient gets a cell of its own while a step is
  followed. -/
  quots : List (Int × Atom) := []

def tables (p : Prog) (h : Hint) : Tables
  | .model => p
  | .hint => h.q
  | .steps => h.steps

def Hint.Inv (T : Tables) (h : Hint) (v : V) : Prop :=
  (∃ ρ, h.cube.Sat ρ ∧ h.shape.inst ρ = v) ∧ ∀ a ∈ h.preds, Tests T a.1 a.2 true v

/-- Kept and invariant, or excluded and harmless. `c.lets` judges a start, or a step from a source. -/
def Enters (c : Context) (I : V → Prop) (from_ : Option V) (w : V) : Prop :=
  (c.lets from_ w = .ok true ∧ I w) ∨ (c.lets from_ w = .ok false ∧ c.base.sound w = true)

/-! ## Constraints and slots from predicates -/

theorem holds_of_tests {T : Tables} {p : Program} {f b w} (same : T .model = p.prog)
    (h : Tests T .model f b w) : p.holds f [w] = .ok b := by
  unfold Tests at h
  rw [same] at h
  simp only [Program.holds, List.map_cons, List.map_nil, h]

theorem admits_true {T : Tables} {p : Program} {w} (same : T .model = p.prog) :
    ∀ {ks : List Constraint}, (∀ k ∈ ks, Tests T .model k.pred true w) → p.admits ks w = .ok true
  | [], _ => rfl
  | k :: ks, h => by
    simp only [Program.admits, Program.meets, holds_of_tests same (h k List.mem_cons_self)]
    exact admits_true same fun j m => h j (List.mem_cons_of_mem _ m)

theorem tests_of_admits {T : Tables} {p : Program} {w} (same : T .model = p.prog) :
    ∀ {ks : List Constraint}, p.admits ks w = .ok true → ∀ k ∈ ks, Tests T .model k.pred true w
  | [], _, _, m => by cases m
  | j :: ks, h, k, m => by
    simp only [Program.admits, Program.meets] at h
    split at h
    · rename_i e
      rcases List.mem_cons.mp m with rfl | m
      · simp only [Program.holds] at e
        split at e <;> cases e
        rename_i r
        unfold Tests
        rw [same]; exact r
      · exact tests_of_admits same h k m
    · rename_i no
      exact absurd h (no · )

/-- The range check and the invariants in `Program.slots`. -/
theorem slots_hold {T : Tables} {p : Program} {w} (same : T .model = p.prog)
    (range : p.bounded = true → within p.prog.defs typeDepth p.state w = .ok true)
    (invs : ∀ f ∈ p.invariants, Tests T .model f true w) : ∀ q ∈ p.slots w, q = .verdict .holds := by
  intro q m
  simp only [Program.slots, List.mem_append, List.mem_map] at m
  rcases m with m | ⟨f, m, rfl⟩
  · split at m
    · rename_i b
      rw [List.mem_singleton.mp m, range b]; rfl
    · cases m
  · have := invs f m
    unfold Tests at this
    rw [same] at this
    rw [this]; rfl

theorem sound_of_slots {p : Program} {w} (h : ∀ q ∈ p.slots w, q = .verdict .holds) :
    p.sound w = true := by
  simp only [Program.sound, List.all_eq_true]
  intro q m
  rw [h q m]; rfl

/-! ## What a certificate says of a state that is reached -/

inductive Land where
  /-- The constraints hold, in order. `cells` are the state's cells in the skeleton, and then each
  predicate of the hint holds. -/
  | keep (limits : List Why) (cells : List Sv) (preds : List Why)
  /-- Some constraints hold and the next one is false. The range check and every invariant of the
  model hold. The hint's predicates are not asked for. -/
  | drop (before : List Why) (last : Why) (range : Case Unit) (invs : List Why)
  /-- The state constraints hold of the target and then every step constraint of the step. The rest is as in
  `keep`. -/
  | cross (limits : List Why) (steps : List Total) (cells : List Sv) (preds : List Why)
  /-- The state constraints hold, some step constraints too, and the next one is false. The rest is as in
  `drop`. -/
  | bar (limits : List Why) (before : List Total) (last : Total) (range : Case Unit) (invs : List Why)
  /-- As `keep`, for a state that shares cells with the source. `still` marks cells whose terms are the source's own. A
  reason `same i j []` then says only that hypothesis `i` is about the source and that frame `j` reads marked cells. What
  every such reason needs of the two states is checked once here. -/
  | rest (limits : List Why) (cells : List Sv) (still : List Bool) (preds : List Why)

def allTrue (T : Tables) (frames : List Frame) (x : Ctx) (s : Sv) (fs : List (Table × Nat))
    (ws : List Why) : Bool := zipAll (fun a w => w.check T frames x a.1 a.2 true s) fs ws

theorem allTrue_sound {T : Tables} {frames x s fs ws ρ} (all : ∀ r ∈ frames, Frame.decides T r = true)
    (v : x.Valid T ρ) (h : allTrue T frames x s fs ws = true) :
    ∀ a ∈ fs, Tests T a.1 a.2 true (s.inst ρ) := fun a m =>
  (zipAll_mem h a m).elim fun _ h => why_sound all v h

def native (fs : List Nat) : List (Table × Nat) := fs.map (.model, ·)

def limits (c : Context) : List (Table × Nat) := native (c.filters.map (·.pred))

theorem of_native {T : Tables} {fs : List Nat} {w} (h : ∀ a ∈ native fs, Tests T a.1 a.2 true w) :
    ∀ f ∈ fs, Tests T .model f true w := fun f m => h (.model, f) (List.mem_map_of_mem m)

/-- The constraints before the first false one hold, and that one is false. -/
def excluded (T : Tables) (frames : List Frame) (x : Ctx) (s : Sv) (last : Why) :
    List Nat → List Why → Bool
  | f :: fs, w :: ws => w.check T frames x .model f true s && excluded T frames x s last fs ws
  | f :: _, [] => last.check T frames x .model f false s
  | [], _ => false

theorem excluded_sound {T : Tables} {p : Program} {frames x s last ρ} (same : T .model = p.prog)
    (all : ∀ r ∈ frames, Frame.decides T r = true) (v : x.Valid T ρ) :
    ∀ {ks : List Constraint} {ws}, excluded T frames x s last (ks.map (·.pred)) ws = true →
      p.admits ks (s.inst ρ) = .ok false
  | [], _, h => by cases h
  | k :: ks, [], h => by
    simp only [Program.admits, Program.meets, holds_of_tests same (why_sound all v h)]
  | k :: ks, w :: ws, h => by
    simp only [List.map_cons, excluded, Bool.and_eq_true] at h
    simp only [Program.admits, Program.meets, holds_of_tests same (why_sound all v h.1)]
    exact excluded_sound same all v h.2

/-- The range check, where the state type states a bound. -/
def inRange (T : Tables) (p : Program) (x : Ctx) (s : Sv) (t : Case Unit) : Bool :=
  !p.bounded || Case.check T (fun x _ => isTrue (sWithin p.prog.defs x.cube typeDepth p.state s)) deep x t

theorem inRange_sound {T : Tables} {p : Program} {x s t ρ} (v : x.Valid T ρ)
    (h : inRange T p x s t = true) (b : p.bounded = true) :
    within p.prog.defs typeDepth p.state (s.inst ρ) = .ok true := by
  simp only [inRange, b, Bool.not_true, Bool.false_or] at h
  refine case_sound (P := within p.prog.defs typeDepth p.state (s.inst ρ) = .ok true)
    (fun y _ v h => ?_) v h
  have := within_agrees (defs := p.prog.defs) (n := typeDepth) (t := p.state) (s := s) v.sat
  rw [isTrue_iff.mp h] at this
  exact this

/-- `same` without cells stands for those of the whole state, which the landing has listed once. -/
def Why.full (cells : List Sv) : Why → Why
  | .same i j [] => .same i j (cells.zipIdx.map fun (s, k) => (.cell k, s))
  | w => w

/-- The first `n` cells, as terms. -/
def ownCells : Nat → Nat → List Sv
  | _, 0 => []
  | i, n + 1 => .cell i :: ownCells (i + 1) n

/-- The marked cells have the terms of the source. The first cell is `i`. -/
def Cube.still (c : Cube) : Nat → List Bool → List Sv → Bool
  | _, [], [] => true
  | i, b :: bs, s :: ss => (!b || c.equal (.cell i) s) && c.still (i + 1) bs ss
  | _, _, _ => false

/-- Every cell that is not `any` is marked. -/
def readsOnly : List Dom → List Bool → Bool
  | [], [] => true
  | .any :: ds, _ :: bs => readsOnly ds bs
  | _ :: ds, b :: bs => b && readsOnly ds bs
  | _, _ => false

/-- The frame is about the states of the hint: its pattern is the skeleton, and each of them satisfies its cube. -/
def Frame.within (h : Hint) (r : Frame) : Bool :=
  let σ := ownCells 0 h.cube.doms.length
  h.cube.seats σ r.cube && h.cube.fits σ r.pat h.shape

/-- A frame that says so is about the states of the hint. -/
def Frame.placed (h : Hint) (r : Frame) : Bool := !r.whole || r.within h

/-- Why a predicate of the hint holds of a state that shares the marked cells with the source. -/
def restTrue (T : Tables) (h : Hint) (frames : List Frame) (x : Ctx) (s : Sv) (still : List Bool) (a : Table × Nat) :
    Why → Bool
  | .same i j [] => match nth x.hyps i, nth frames j with
    | some ⟨tb, n, [old], .call g [.var 0], b⟩, some r =>
      r.whole && (a.1.same tb && (a.1.same r.table && (Nat.beq a.2 g && (Nat.beq a.2 r.f && (Nat.beq n budget &&
        (beqBool b true && (readsOnly r.doms still && x.cube.fits (ownCells 0 h.cube.doms.length) h.shape old)))))))
    | _, _ => false
  | w => w.check T frames x a.1 a.2 true s

def land (c : Context) (h : Hint) (frames : List Frame) (x : Ctx) (s : Sv) : Land → Bool
  | .keep ls cells ps =>
    let T := tables c.base.prog h
    allTrue T frames x s (limits c) ls && (x.cube.seats cells h.cube &&
      (x.cube.fits cells h.shape s && allTrue T frames x s h.preds (ps.map (Why.full cells))))
  | .drop before last range invs =>
    let T := tables c.base.prog h
    excluded T frames x s last (c.filters.map (·.pred)) before &&
      (inRange T c.base x s range && allTrue T frames x s (native c.base.invariants) invs)
  | .rest ls cells still ps =>
    let T := tables c.base.prog h
    allTrue T frames x s (limits c) ls && (x.cube.seats cells h.cube && (x.cube.fits cells h.shape s &&
      (x.cube.seats (ownCells 0 h.cube.doms.length) h.cube && (x.cube.still 0 still cells &&
        zipAll (restTrue T h frames x s still) h.preds ps))))
  -- A start and a step without step constraints have no such answer.
  | .cross .. | .bar .. => false

/-- Cases first, then one answer in each. -/
abbrev Landing := Case Land

def lands (c : Context) (h : Hint) (frames : List Frame) (x : Ctx) (s : Sv) (t : Landing) : Bool :=
  Case.check (tables c.base.prog h) (fun x l => land c h frames x s l) deep x t

/-! ### Cells that a step left alone -/

/-- What the checks below take for granted of the frames. Both parts are checked once for a proof. -/
def Framed (T : Tables) (h : Hint) (frames : List Frame) : Prop :=
  ∀ r ∈ frames, Frame.decides T r = true ∧ Frame.placed h r = true

theorem ownCells_at {ρ} : ∀ {n k i}, i < n → assign (ownCells k n) ρ i = ρ (k + i)
  | 0, _, _, h => by omega
  | _ + 1, _, 0, _ => rfl
  | n + 1, k, i + 1, h => by
    have := ownCells_at (ρ := ρ) (n := n) (k := k + 1) (i := i) (by omega)
    simp only [assign, ownCells, nth] at this ⊢
    rw [this]
    congr 1
    omega

theorem ownCells_past : ∀ {n k i}, n ≤ i → nth (ownCells k n) i = none
  | 0, _, _, _ => rfl
  | _ + 1, _, 0, h => by omega
  | n + 1, k, i + 1, h => ownCells_past (n := n) (k := k + 1) (i := i) (by omega)

theorem ownCells_length : ∀ {n k}, (ownCells k n).length = n
  | 0, _ => rfl
  | n + 1, k => by simp only [ownCells, List.length_cons, ownCells_length]

theorem zipAll_length {α β} {f : α → β → Bool} : ∀ {as bs}, zipAll f as bs = true → as.length = bs.length
  | [], [], _ => rfl
  | [], _ :: _, h => by cases h
  | _ :: _, [], h => by cases h
  | _ :: as, _ :: bs, h => by
    simp only [zipAll, Bool.and_eq_true] at h
    simp only [List.length_cons, zipAll_length h.2]

/-- A cell that is read has the same value before and after. -/
theorem still_sound {c : Cube} {ρ} (sat : c.Sat ρ) : ∀ {ds bs ss k}, c.still k bs ss = true →
    readsOnly ds bs = true → ∀ {i d}, nth ds i = some d → d ≠ .any → assign ss ρ i = ρ (k + i)
  | [], _, _, _, _, _, _, _, e, _ => by cases e
  | _ :: _, [], _, _, _, r, _, _, _, _ => by simp [readsOnly] at r
  | _ :: _, _ :: _, [], _, h, _, _, _, _, _ => by cases h
  | e :: ds, b :: bs, s :: ss, k, h, r, i, d, at_, ne => by
    simp only [Cube.still, Bool.and_eq_true] at h
    have rest : readsOnly ds bs = true := by
      cases e <;> simp only [readsOnly, Bool.and_eq_true] at r <;> first | exact r | exact r.2
    cases i with
    | zero =>
      cases at_
      have : b = true := by
        cases e <;> simp only [readsOnly, Bool.and_eq_true] at r <;> first | exact r.1 | exact absurd rfl ne
      subst this
      simp only [Bool.not_true, Bool.false_or] at h
      exact (equal_sound sat h.1).symm
    | succ i =>
      have := still_sound sat (k := k + 1) h.2 rest (i := i) at_ ne
      simp only [assign, nth] at this ⊢
      rw [this]
      congr 1
      omega

theorem restTrue_sound {T : Tables} {h : Hint} {frames x s cells still a w ρ}
    (all : Framed T h frames) (v : x.Valid T ρ) (seats : x.cube.seats cells h.cube = true)
    (fits : x.cube.fits cells h.shape s = true)
    (source : x.cube.seats (ownCells 0 h.cube.doms.length) h.cube = true) (same : x.cube.still 0 still cells = true)
    (ok : restTrue T h frames x s still a w = true) : Tests T a.1 a.2 true (s.inst ρ) := by
  unfold restTrue at ok
  split at ok
  · split at ok
    · rename_i i j tb n old g b r e k
      simp only [Bool.and_eq_true] at ok
      obtain ⟨whole, t1, t2, f1, f2, n1, b1, read, old_⟩ := ok
      cases table_same t1
      cases Nat.eq_of_beq_eq_true f1
      cases Nat.eq_of_beq_eq_true n1
      cases beqBool_iff.mp b1
      obtain ⟨decides, within⟩ := all r (nth_mem k)
      simp only [Frame.placed, whole, Bool.not_true, Bool.false_or, Frame.within, Bool.and_eq_true] at within
      obtain ⟨inside, pat⟩ := within
      have before : Tests T a.1 a.2 true (old.inst ρ) := tests_iff.mpr (v.hyps _ (nth_mem e))
      -- Both states as assignments of the hint's cells, and then as those of the frame's.
      have sat₁ := seats_sound v.sat source
      have sat₂ := seats_sound v.sat seats
      have size : r.doms.length = h.cube.doms.length := by
        have := inside
        simp only [Cube.seats, Bool.and_eq_true] at this
        exact (zipAll_length this.1).trans ownCells_length
      have agree : Agree r.cube (assign (ownCells 0 h.cube.doms.length) (assign (ownCells 0 h.cube.doms.length) ρ))
          (assign (ownCells 0 h.cube.doms.length) (assign cells ρ)) := by
        intro i ne
        by_cases le : i < h.cube.doms.length
        · rw [ownCells_at le, ownCells_at le, Nat.zero_add, ownCells_at le, Nat.zero_add]
          obtain ⟨d, at_⟩ : ∃ d, nth r.doms i = some d := by
            rw [nth_get, List.getElem?_eq_getElem (size ▸ le)]
            exact ⟨_, rfl⟩
          have := still_sound v.sat same read at_ fun any => ne (at_.trans (congrArg some any))
          rw [this, Nat.zero_add]
        · simp only [assign, ownCells_past (Nat.le_of_not_lt le)]
      have one := frame_sound decides (seats_sound sat₁ inside) (seats_sound sat₂ inside) agree
      rw [fits_sound sat₁ pat, fits_sound sat₂ pat, fits_sound v.sat old_, fits_sound v.sat fits, ← table_same t2,
        ← Nat.eq_of_beq_eq_true f2] at one
      rw [tests_iff, ← one]
      exact tests_iff.mp before
    · cases ok
  · exact why_sound (fun r m => (all r m).1) v ok

/-- `flat`: only the state constraints matter, since there is no source or no step constraint. -/
theorem lands_sound {c : Context} {h : Hint} {frames from_}
    (flat : ∀ w, c.lets from_ w = c.base.admits c.filters w)
    (framed : Framed (tables c.base.prog h) h frames) :
    GoalSound (tables c.base.prog h) (lands c h frames)
      (Enters c (h.Inv (tables c.base.prog h)) from_) := by
  have all := fun r m => (framed r m).1
  intro x s t ρ v ok
  refine case_sound (P := Enters c (h.Inv (tables c.base.prog h)) from_ (s.inst ρ))
    (fun y l v ok => ?_) v ok
  cases l with
  | keep ls cells ps =>
    simp only [land, Bool.and_eq_true] at ok
    obtain ⟨lim, seats, fits, ps⟩ := ok
    refine .inl ⟨(flat _).trans
      (admits_true (T := tables c.base.prog h) rfl fun k m => ?_), ?_, allTrue_sound all v ps⟩
    · exact of_native (allTrue_sound all v lim) k.pred (List.mem_map_of_mem m)
    · exact ⟨_, seats_sound v.sat seats, fits_sound v.sat fits⟩
  | rest ls cells still ps =>
    simp only [land, Bool.and_eq_true] at ok
    obtain ⟨lim, seats, fits, source, same, ps⟩ := ok
    refine .inl ⟨(flat _).trans
      (admits_true (T := tables c.base.prog h) rfl fun k m => ?_), ?_, fun a m => ?_⟩
    · exact of_native (allTrue_sound all v lim) k.pred (List.mem_map_of_mem m)
    · exact ⟨_, seats_sound v.sat seats, fits_sound v.sat fits⟩
    · obtain ⟨w, ok⟩ := zipAll_mem ps a m
      exact restTrue_sound framed v seats fits source same ok
  | drop before last range invs =>
    simp only [land, Bool.and_eq_true] at ok
    obtain ⟨out, range, invs⟩ := ok
    exact .inr ⟨(flat _).trans
        (excluded_sound (T := tables c.base.prog h) rfl all v out),
      sound_of_slots (slots_hold (T := tables c.base.prog h) rfl (inRange_sound v range)
        (of_native (allTrue_sound all v invs)))⟩
  | cross => cases ok
  | bar => cases ok

/-! ## A step under step constraints

The state constraints come first and are asked of the target alone. Then come the step constraints, in order, on
the source and the target. Nothing is asked after the first that is false. -/

/-- The step constraint is `b` of the step from `a` to `s`. -/
def stepIs (T : Tables) (x : Ctx) (a s : Sv) (b : Bool) (k : Constraint) (t : Total) : Bool :=
  t.check T .model deep (some b) x budget [a, s] (.call k.pred [.var 0, .var 1])

/-- The step constraints before the first false one hold, and that one is false. -/
def barred (T : Tables) (x : Ctx) (a s : Sv) (last : Total) : List Constraint → List Total → Bool
  | k :: ks, t :: ts => stepIs T x a s true k t && barred T x a s last ks ts
  | k :: _, [] => stepIs T x a s false k last
  | [], _ => false

def landFrom (c : Context) (h : Hint) (frames : List Frame) (a : Sv) (x : Ctx) (s : Sv) : Land → Bool
  | .cross ls ts cells ps => land c h frames x s (.keep ls cells ps) &&
      zipAll (stepIs (tables c.base.prog h) x a s true) c.steps ts
  | .bar ls before last range invs =>
    let T := tables c.base.prog h
    allTrue T frames x s (limits c) ls && (barred T x a s last c.steps before &&
      (inRange T c.base x s range && allTrue T frames x s (native c.base.invariants) invs))
  | .drop before last range invs => land c h frames x s (.drop before last range invs)
  | .keep .. | .rest .. => false

/-- The same of a source and a target in a pair, in cases. -/
def landsFrom (c : Context) (h : Hint) (frames : List Frame) (x : Ctx) (p : Sv) (t : Landing) : Bool :=
  match p.fields x.cube with
  | some (_, [a, s]) => Case.check (tables c.base.prog h) (fun x l => landFrom c h frames a x s l) deep x t
  | _ => false

theorem holds_pair {p : Program} {f v w b}
    (h : eval p.prog budget [v, w] (.call f [.var 0, .var 1]) = .ok (.bool b)) : p.holds f [v, w] = .ok b := by
  have same : eval p.prog budget [] (.call f ([v, w].map .lit)) =
      eval p.prog budget [v, w] (.call f [.var 0, .var 1]) := by
    rw [show budget = budget - 2 + 2 from rfl]
    rfl
  simp only [Program.holds, same, h]

theorem stepIs_sound {T : Tables} {p : Program} {x a s b k t ρ} (same : T .model = p.prog) (v : x.Valid T ρ)
    (h : stepIs T x a s b k t = true) : p.holds k.pred [a.inst ρ, s.inst ρ] = .ok b := by
  obtain ⟨r, e, w⟩ := total_sound h ρ v
  cases beqBool_iff.mp w
  rw [same] at e
  exact holds_pair e

theorem meets_true {p : Program} {vs} : ∀ {ks : List Constraint}, (∀ k ∈ ks, p.holds k.pred vs = .ok true) →
    p.meets vs ks = .ok true
  | [], _ => rfl
  | k :: ks, h => by
    simp only [Program.meets, h k List.mem_cons_self]
    exact meets_true fun j m => h j (List.mem_cons_of_mem _ m)

theorem barred_sound {T : Tables} {p : Program} {x a s last ρ} (same : T .model = p.prog) (v : x.Valid T ρ) :
    ∀ {ks ts}, barred T x a s last ks ts = true → p.meets [a.inst ρ, s.inst ρ] ks = .ok false
  | [], _, h => by cases h
  | k :: ks, [], h => by simp only [Program.meets, stepIs_sound same v h]
  | k :: ks, t :: ts, h => by
    simp only [barred, Bool.and_eq_true] at h
    simp only [Program.meets, stepIs_sound same v h.1]
    exact barred_sound same v h.2

theorem lets_from {c : Context} {v w b} (ok : c.base.admits c.filters w = .ok true)
    (h : c.base.meets [v, w] c.steps = .ok b) : c.lets (some v) w = .ok b := by
  simp only [Context.lets, ok, h]

theorem landFrom_sound {c : Context} {h : Hint} {frames x a s l ρ}
    (all : ∀ r ∈ frames, Frame.decides (tables c.base.prog h) r = true) (v : x.Valid (tables c.base.prog h) ρ)
    (ok : landFrom c h frames a x s l = true) :
    Enters c (h.Inv (tables c.base.prog h)) (some (a.inst ρ)) (s.inst ρ) := by
  have admitted : ∀ {ls}, allTrue (tables c.base.prog h) frames x s (limits c) ls = true →
      c.base.admits c.filters (s.inst ρ) = .ok true := fun lim =>
    admits_true (T := tables c.base.prog h) rfl fun k m =>
      of_native (allTrue_sound all v lim) k.pred (List.mem_map_of_mem m)
  cases l with
  | keep => cases ok
  | rest => cases ok
  | cross ls ts cells ps =>
    simp only [landFrom, land, Bool.and_eq_true] at ok
    obtain ⟨⟨lim, seats, fits, ps⟩, steps⟩ := ok
    refine .inl ⟨lets_from (admitted lim) (meets_true fun k m => ?_),
      ⟨_, seats_sound v.sat seats, fits_sound v.sat fits⟩, allTrue_sound all v ps⟩
    obtain ⟨t, h⟩ := zipAll_mem steps k m
    exact stepIs_sound rfl v h
  | bar ls before last range invs =>
    simp only [landFrom, Bool.and_eq_true] at ok
    obtain ⟨lim, out, range, invs⟩ := ok
    exact .inr ⟨lets_from (admitted lim) (barred_sound rfl v out),
      sound_of_slots (slots_hold (T := tables c.base.prog h) rfl (inRange_sound v range)
        (of_native (allTrue_sound all v invs)))⟩
  | drop before last range invs =>
    simp only [landFrom, land, Bool.and_eq_true] at ok
    obtain ⟨out, range, invs⟩ := ok
    have no := excluded_sound (T := tables c.base.prog h) rfl all v out
    exact .inr ⟨by simp only [Context.lets, no],
      sound_of_slots (slots_hold (T := tables c.base.prog h) rfl (inRange_sound v range)
        (of_native (allTrue_sound all v invs)))⟩

theorem landsFrom_sound {c : Context} {h : Hint} {frames}
    (all : ∀ r ∈ frames, Frame.decides (tables c.base.prog h) r = true) :
    GoalSound (tables c.base.prog h) (landsFrom c h frames) fun p =>
      ∃ i v w, p = .con i [v, w] ∧ Enters c (h.Inv (tables c.base.prog h)) (some v) w := by
  intro x p t ρ v ok
  unfold landsFrom at ok
  split at ok
  · rename_i i a s e
    exact ⟨i, _, _, fields_sound v.sat e, case_sound (fun _ _ v ok => landFrom_sound all v ok) v ok⟩
  · cases ok

/-! ## One path through an action -/

inductive Pick where
  /-- A branch, or an element of a domain whose length is known. -/
  | at (i : Nat)
  /-- An element of `maps(keys, values)`: for each key the place of its value. -/
  | map (is : List Nat)
  /-- An element that `cover` knows to be there. -/
  | member (i : Nat)
  /-- An element of a domain of known values, by a term that has only such values. -/
  | term (s : Sv)
  /-- An element of `maps(keys, values)`: for each key a term that has only such values. -/
  | terms (ss : List Sv)
  /-- An integer of a range, by a term that the cube puts between its ends. So the range is not empty. -/
  | within (s : Sv)

def choose (vs : List V) : List Nat → Option (List V)
  | [] => some []
  | i :: is => match nth vs i, choose vs is with
    | some v, some rest => some (v :: rest)
    | _, _ => none

/-- The map that a pick names, at the fuel `n` of the domain. -/
def pickMap (p : Prog) (c : Cube) (n : Nat) (env : List Sv) (d : Core) (is : List Nat) : Option V :=
  match n, d with
  | m + 1, .op .maps args => match sEvals (sev p c m env) args with
    | .ok [k, v] => match values c k, values c v with
      | some ks, some vs => match choose vs is with
        | some xs => if Nat.beq xs.length ks.length then some (.list (List.zipWith pairOf ks xs)) else none
        | none => none
      | _, _ => none
    | _ => none
  | _, _ => none

/-- The entries of a map, from known keys to terms. -/
def pairs : List V → List Sv → List Sv
  | k :: ks, s :: ss => .con 0 [.val k, s] :: pairs ks ss
  | _, _ => []

theorem pairs_inst {ρ : Nat → V} : ∀ {ks ss}, insts ρ (pairs ks ss) = List.zipWith pairOf ks (insts ρ ss)
  | [], _ => by simp [pairs, insts]
  | _ :: _, [] => by simp [pairs, insts]
  | k :: ks, s :: ss => by
    simp only [pairs, insts, Sv.inst, pairs_inst (ks := ks), List.zipWith_cons_cons, pairOf]

/-- The map that such terms make, at the fuel `n` of the domain. -/
def termMap (p : Prog) (c : Cube) (n : Nat) (env : List Sv) (d : Core) (ss : List Sv) : Option Sv :=
  match n, d with
  | m + 1, .op .maps args => match sEvals (sev p c m env) args with
    | .ok [k, v] => match values c k, values c v with
      | some ks, some vs => if Nat.beq ss.length ks.length && ss.all (c.inDom [] (.fin vs)) then
          some (.list (pairs ks ss)) else none
      | _, _ => none
    | _ => none
  | _, _ => none

/-- Is this term an integer of the range, whatever the cells hold? -/
def inRangeOf (p : Prog) (c : Cube) (n : Nat) (env : List Sv) (d : Core) (s : Sv) : Bool :=
  match rangeOf p c n env d, s.form c with
  | some (x, y), some z => c.entails (x.sub z) && c.entails (z.sub y)
  | _, _ => false

theorem inRangeOf_sound {p : Prog} {c : Cube} {n env d s ρ} (sat : c.Sat ρ) (h : inRangeOf p c n env d s = true) :
    ∃ vs, eval p n (env.map (Sv.inst ρ)) d = .ok (.list vs) ∧ s.inst ρ ∈ vs := by
  unfold inRangeOf at h
  split at h <;> try contradiction
  rename_i x y z found form
  simp only [Bool.and_eq_true] at h
  obtain ⟨vs, dom, each⟩ := rangeOf_sound sat found
  have low := entails_sound sat h.1
  have high := entails_sound sat h.2
  simp only [Atom.Holds, sub_eval] at low high
  exact ⟨vs, dom, (each _).mpr ⟨_, form_sound sat form, by omega, by omega⟩⟩

abbrev Follower := Stack → Nat → List Sv → Act → List Pick → Option Sv

def followAct (p : Prog) (c : Cube) (rec : Follower) (s : Stack) (n : Nat) (env : List Sv)
    (ps : List Pick) : Act → Option Sv
  | .ret e => match sev p c n env e with
    | .ok v => match s with
      | [] => match ps with
        | [] => some v
        | _ => none
      | (m, env', b) :: s => rec s m (v :: env') b ps
    | _ => none
  | .require e a => if isTrue ((sev p c n env e).bind (Sv.truth c)) then rec s n env a ps else none
  | .let_ e a => match sev p c n env e with
    | .ok v => rec s n (v :: env) a ps
    | _ => none
  | .ite e a b => match (sev p c n env e).bind (Sv.truth c) with
    | .ok true => rec s n env a ps
    | .ok false => rec s n env b ps
    | _ => none
  | .any d a => match ps with
    | .at i :: ps => match sElements c (sev p c n env d) with
      | .ok ss => match nth ss i with
        | some e => rec s n (e :: env) a ps
        | none => none
      | _ => none
    | .map is :: ps => match pickMap p c n env d is with
      | some m => rec s n (.val m :: env) a ps
      | none => none
    | .member i :: ps => match cover p deep c [] n env d with
      | some k => match nth k.has i with
        | some v => rec s n (.val v :: env) a ps
        | none => none
      | none => none
    | .term t :: ps => match sElements c (sev p c n env d) with
      | .ok ss => match knowns c ss with
        | some vs => if c.inDom [] (.fin vs) t then rec s n (t :: env) a ps else none
        | none => none
      | _ => none
    | .terms ts :: ps => match termMap p c n env d ts with
      | some m => rec s n (m :: env) a ps
      | none => none
    | .within t :: ps => if inRangeOf p c n env d t then rec s n (t :: env) a ps else none
    | [] => none
  | .arms as => match ps with
    | .at i :: ps => match nth as i with
      | some a => rec s n env a ps
      | none => none
    | _ => none
  | .call f args => match sEvals (sev p c n env) args, nth p.acts f with
    | .ok vs, some b => rec s n (sFrame vs []) b ps
    | _, _ => none
  | .bind a b => rec ((n, env, b) :: s) n env a ps
  | .match_ _ e arms => match sev p c n env e with
    | .ok v => match sSelect c (sev p c n) v env arms with
      | .ok (some (env', b)) => rec s n env' b ps
      | _ => none
    | _ => none
  | .unused => none

/-- The state at the end of a path, if every guard on it is known to hold. -/
def follow (p : Prog) (c : Cube) : Nat → Follower
  | 0, _, _, _, _, _ => none
  | k + 1, s, n, env, a, ps => match n with
    | 0 => none
    | n + 1 => followAct p c (follow p c k) s n env ps a

/-- If the run goes through, one of its states satisfies `P`. -/
def Gives (r : Run) (P : V → Prop) : Prop := ∀ ws f, r = .done ws f → ∃ w ∈ ws, P w

theorem done_join {a b : Run} {ws f} (h : a.join b = .done ws f) :
    ∃ us g vs g', a = .done us g ∧ b = .done vs g' ∧ ws = us ++ vs := by
  cases a <;> cases b <;> simp only [Run.join, reduceCtorEq, Run.done.injEq] at h
  exact ⟨_, _, _, _, rfl, rfl, h.1.symm⟩

theorem gives_right {a b : Run} {P} (h : Gives b P) : Gives (a.join b) P := fun ws f e => by
  obtain ⟨us, g, vs, g', rfl, rfl, rfl⟩ := done_join e
  obtain ⟨w, m, p⟩ := h _ _ rfl
  exact ⟨w, List.mem_append_right _ m, p⟩

theorem gives_runs {α} {f : α → Run} {P a} : ∀ {as}, a ∈ as → Gives (f a) P → Gives (runs f as) P
  | [], m, _ => by cases m
  | b :: as, m, h => by
    rcases List.mem_cons.mp m with rfl | m
    · intro ws f e
      obtain ⟨us, g, vs, g', eu, _, rfl⟩ := done_join e
      obtain ⟨w, m, p⟩ := h _ _ eu
      exact ⟨w, List.mem_append_left _ m, p⟩
    · exact gives_right (gives_runs m h)

theorem gives_bind {rn : Runner} {env b r P} (h : Gives r fun w => Gives (rn (w :: env) b) P) :
    Gives (rnBind rn env b r) P := by
  cases r with
  | gap => intro _ _ e; cases e
  | done ws f =>
    obtain ⟨w, m, h⟩ := h _ _ rfl
    exact gives_right (gives_runs m h)

/-- The rest of the stack can take a result to `w`. -/
def Leads (p : Prog) (ρ : Nat → V) (w : V) : Stack → V → Prop
  | [], u => u = w
  | (n, env, b) :: s, u => Gives (run p n (u :: env.map (Sv.inst ρ)) b) (Leads p ρ w s)

def Follows (p : Prog) (c : Cube) (rec : Follower) : Prop :=
  ∀ {s n env a ps r ρ}, c.Sat ρ → rec s n env a ps = some r →
    Gives (run p n (env.map (Sv.inst ρ)) a) (Leads p ρ (r.inst ρ) s)

theorem choose_mem {vs : List V} : ∀ {is xs}, choose vs is = some xs → ∀ x ∈ xs, x ∈ vs
  | [], _, h, _, m => by cases h; cases m
  | i :: is, _, h, x, m => by
    unfold choose at h
    split at h <;> cases h
    rename_i e e'
    rcases List.mem_cons.mp m with rfl | m
    · exact nth_mem e
    · exact choose_mem e' x m

theorem pickMap_sound {p : Prog} {c : Cube} {ρ n env d is w} (sat : c.Sat ρ)
    (h : pickMap p c n env d is = some w) : ∃ ks vs xs,
      eval p n (env.map (Sv.inst ρ)) d = opMaps ks vs ∧ xs.length = ks.length ∧ (∀ x ∈ xs, x ∈ vs) ∧
        w = .list (List.zipWith pairOf ks xs) := by
  unfold pickMap at h
  split at h <;> try contradiction
  rename_i m args
  split at h <;> try contradiction
  rename_i k u r
  split at h <;> try contradiction
  rename_i ks vs hk hv
  split at h <;> try contradiction
  rename_i xs ch
  split at h <;> cases h
  rename_i len
  refine ⟨ks, vs, xs, ?_, Nat.eq_of_beq_eq_true len, choose_mem ch, rfl⟩
  have a' := evals_agrees (es := args) fun e => sev_agrees (p := p) (n := m) (env := env) (e := e) sat
  rw [r] at a'
  change (evals (eval p m _) args).bind (apply .maps) = _
  rw [show evals _ _ = _ from a']
  simp only [insts, values_sound sat hk, values_sound sat hv]
  rfl

theorem termMap_sound {p : Prog} {c : Cube} {ρ n env d ss w} (sat : c.Sat ρ)
    (h : termMap p c n env d ss = some w) : ∃ ks vs xs,
      eval p n (env.map (Sv.inst ρ)) d = opMaps ks vs ∧ xs.length = ks.length ∧ (∀ x ∈ xs, x ∈ vs) ∧
        w.inst ρ = .list (List.zipWith pairOf ks xs) := by
  unfold termMap at h
  split at h <;> try contradiction
  rename_i m args
  split at h <;> try contradiction
  rename_i k u r
  split at h <;> try contradiction
  rename_i ks vs hk hv
  split at h <;> cases h
  rename_i ok
  simp only [Bool.and_eq_true, List.all_eq_true] at ok
  refine ⟨ks, vs, insts ρ ss, ?_, by rw [insts_length]; exact Nat.eq_of_beq_eq_true ok.1, fun x m => ?_,
    by rw [Sv.inst, pairs_inst]⟩
  · have a' := evals_agrees (es := args) fun e => sev_agrees (p := p) (n := m) (env := env) (e := e) sat
    rw [r] at a'
    change (evals (eval p m _) args).bind (apply .maps) = _
    rw [show evals _ _ = _ from a']
    simp only [insts, values_sound sat hk, values_sound sat hv]
    rfl
  · rw [insts_map] at m
    obtain ⟨s, at_, rfl⟩ := List.mem_map.mp m
    exact inDom_sound (σ := []) sat (ok.2 s at_)

theorem gives_maps {f : V → Run} {P ks vs xs} (len : xs.length = ks.length) (all : ∀ x ∈ xs, x ∈ vs)
    (h : Gives (f (.list (List.zipWith pairOf ks xs))) P) :
    Gives (Run.after (elements (opMaps ks vs)) (runs f)) P := by
  cases o : opMaps ks vs with
  | ok v =>
    cases v with
    | list ms => exact gives_runs ((maps_cells o).mpr ⟨xs, len, all, rfl⟩) h
    | _ => unfold opMaps at o; split at o <;> cases o
  | fault => unfold opMaps at o; split at o <;> cases o
  | gap => intro _ _ e; cases e

theorem followAct_sound {p : Prog} {c : Cube} {rec : Follower} (ih : Follows p c rec)
    {s n env ps a r ρ} (sat : c.Sat ρ) (h : followAct p c rec s n env ps a = some r) :
    Gives (run p (n + 1) (env.map (Sv.inst ρ)) a) (Leads p ρ (r.inst ρ) s) := by
  cases a with
  | ret e =>
    simp only [followAct] at h
    split at h <;> try contradiction
    rename_i v k
    change Gives (Run.after (eval p n _ e) _) _
    rw [sev_ok sat k]
    intro ws f e
    cases e
    refine ⟨_, List.mem_cons_self, ?_⟩
    split at h
    · split at h <;> cases h
      exact rfl
    · exact ih (env := v :: _) sat h
  | require e a =>
    simp only [followAct] at h
    split at h <;> try contradiction
    rename_i k
    have one := truth_cases sat (sev_agrees (p := p) (n := n) (env := env) (e := e) sat)
    rw [isTrue_iff.mp k] at one
    change Gives (onBool (eval p n _ e) (fun _ => run p n _ a) (fun _ => .done [] false)
      (.done [] true) .gap) _
    rw [show eval _ _ _ _ = _ from one]
    exact ih sat h
  | let_ e a =>
    simp only [followAct] at h
    split at h <;> try contradiction
    rename_i v k
    change Gives (Run.after (eval p n _ e) _) _
    rw [sev_ok sat k]
    exact ih (env := v :: env) sat h
  | ite e a b =>
    simp only [followAct] at h
    change Gives (onBool (eval p n _ e) (fun _ => run p n _ a) (fun _ => run p n _ b)
      (.done [] true) .gap) _
    have one := truth_cases sat (sev_agrees (p := p) (n := n) (env := env) (e := e) sat)
    split at h <;> try contradiction
    · rename_i k; rw [k] at one; rw [show eval _ _ _ _ = _ from one]; exact ih sat h
    · rename_i k; rw [k] at one; rw [show eval _ _ _ _ = _ from one]; exact ih sat h
  | any d a =>
    simp only [followAct] at h
    split at h <;> try contradiction
    · split at h <;> try contradiction
      rename_i ss k
      split at h <;> try contradiction
      rename_i e m
      have d' := elements_agrees sat (sev_agrees (p := p) (n := n) (env := env) (e := d) sat)
      rw [k] at d'
      change Gives (Run.after (elements (eval p n _ d)) _) _
      rw [show elements _ = _ from d']
      exact gives_runs (a := e.inst ρ) (by rw [insts_map]; exact List.mem_map_of_mem (nth_mem m))
        (ih (env := e :: env) sat h)
    · split at h <;> try contradiction
      rename_i m k
      obtain ⟨ks, vs, xs, dom, len, all, rfl⟩ := pickMap_sound sat k
      change Gives (Run.after (elements (eval p n _ d)) _) _
      rw [dom]
      exact gives_maps len all (ih (env := .val _ :: env) sat h)
    · split at h <;> try contradiction
      rename_i k found
      split at h <;> try contradiction
      rename_i v m
      obtain ⟨ws, val, _, has⟩ := cover_sound sat (fun _ m => by cases m) found
      change Gives (Run.after (elements (eval p n _ d)) _) _
      rw [val]
      exact gives_runs (has v (nth_mem m)) (ih (env := .val v :: env) sat h)
    · split at h <;> try contradiction
      rename_i ss k
      split at h <;> try contradiction
      rename_i vs known
      split at h <;> try contradiction
      rename_i dom
      have d' := elements_agrees sat (sev_agrees (p := p) (n := n) (env := env) (e := d) sat)
      rw [k] at d'
      change Gives (Run.after (elements (eval p n _ d)) _) _
      rw [show elements _ = _ from d', knowns_sound sat known]
      exact gives_runs (inDom_sound (σ := []) sat dom) (ih (env := _ :: env) sat h)
    · split at h <;> try contradiction
      rename_i m k
      obtain ⟨ks, vs, xs, dom, len, all, e⟩ := termMap_sound sat k
      change Gives (Run.after (elements (eval p n _ d)) _) _
      rw [dom]
      exact gives_maps len all (e ▸ ih (env := m :: env) sat h)
    · split at h <;> try contradiction
      rename_i inside
      obtain ⟨vs, dom, has⟩ := inRangeOf_sound sat inside
      change Gives (Run.after (elements (eval p n _ d)) _) _
      rw [dom]
      exact gives_runs has (ih (env := _ :: env) sat h)
  | arms as =>
    simp only [followAct] at h
    split at h <;> try contradiction
    split at h <;> try contradiction
    rename_i a m
    exact gives_runs (nth_mem m) (ih sat h)
  | call f args =>
    simp only [followAct] at h
    split at h <;> try contradiction
    rename_i vs b k found
    have a' := evals_agrees (es := args)
      fun e => sev_agrees (p := p) (n := n) (env := env) (e := e) sat
    rw [k] at a'
    change Gives (Run.after (evals (eval p n _) args) _) _
    rw [show evals _ _ = _ from a']
    simp only [Run.after, found]
    rw [show ([] : List V) = insts ρ [] from rfl, frame_insts, insts_map]
    exact ih sat h
  | bind a b => exact gives_bind (ih sat h)
  | match_ part e arms =>
    simp only [followAct] at h
    split at h <;> try contradiction
    rename_i v k
    split at h <;> try contradiction
    rename_i env' b l
    have a' := select_agrees (β := Act) (f := eval p n) sat (mirror sat n).ev
      (s := v) (env := env) (arms := arms)
    rw [show sSelect c (sinterp p c n).ev v env arms = _ from l] at a'
    change Gives (Run.after (eval p n _ e) fun v => Run.after (select (eval p n) v _ arms) _) _
    rw [sev_ok sat k]
    change Gives (Run.after (select (eval p n) _ _ arms) _) _
    rw [← insts_map, show select _ _ _ _ = _ from a']
    simp only [armOf, Option.map_some, Run.after]
    rw [insts_map]
    exact ih sat h
  | unused => cases h

theorem follow_sound {p : Prog} {c : Cube} : ∀ {k}, Follows p c (follow p c k)
  | 0, _, _, _, _, _, _, _, _, h => by cases h
  | k + 1, s, n, env, a, ps, r, _, sat, h => by
    cases n with
    | zero => cases h
    | succ n =>
      change followAct p c (follow p c k) s n env ps a = some r at h
      exact followAct_sound (follow_sound (k := k)) sat h

/-! ## Initialization -/

/-- Nothing is assumed: no cell, no fact and no hypothesis. -/
def nothing : Ctx := ⟨⟨[], []⟩, []⟩

theorem nothing_valid {T ρ} : nothing.Valid T ρ :=
  ⟨⟨fun _ _ h => (by cases h), fun _ m => (by cases m)⟩, fun _ m => (by cases m)⟩

/-- The path `pick` ends in a state that the constraints admit. A step constraint judges no start. -/
def startRest (c : Context) (i : Nat) (pick : List Pick) : Bool :=
  match follow c.base.prog nothing.cube deep [] budget [] (.call i []) pick with
  | some s => match s.known nothing.cube with
    | some v => holds (c.lets none v)
    | none => false
  | none => false

/-- The frames from `a` up to `b` are what they say. -/
def decided (T : Tables) : List Frame → Nat → Nat → Bool
  | [], _, _ => true
  | _ :: _, _, 0 => true
  | r :: rs, 0, b + 1 => r.decides T && decided T rs 0 b
  | _ :: rs, a + 1, b + 1 => decided T rs a b

theorem decided_none {T : Tables} {rs a} : decided T rs a 0 = true := by cases rs <;> cases a <;> rfl

private theorem zipAll_cut {α β} {f : α → β → Bool} (n : Nat) (xs : List α) (ys : List β)
    (l : zipAll f (xs.take n) (ys.take n) = true)
    (r : zipAll f (xs.drop n) (ys.drop n) = true) : zipAll f xs ys = true := by
  induction n generalizing xs ys with
  | zero => exact r
  | succ n ih =>
    cases xs <;> cases ys <;> simp only [List.take, List.drop, zipAll, Bool.and_eq_true] at l r ⊢
    · contradiction
    · contradiction
    · exact ⟨l.1, ih _ _ l.2 r⟩

/-- Keep the two halves of a wide case split in different kernel declarations.
Cut the contexts and the children at the same position, retaining the arity check. -/
private def caseHalves (n : Nat) (T : Tables) (f : Ctx → Unit → Bool) (k : Nat) (x : Ctx) :
    Case Unit → Bool × Bool
  | .leaf a => (f x a, true)
  | .move m kids => match m.open T x with
    | none => (false, false)
    | some xs =>
      let check := Case.check T f k
      (zipAll check (xs.take n) (kids.take n), zipAll check (xs.drop n) (kids.drop n))

private theorem caseHalves_sound {n T f k x t} (l : (caseHalves n T f k x t).1 = true)
    (r : (caseHalves n T f k x t).2 = true) : Case.check T f (k + 1) x t = true := by
  cases t with
  | leaf => exact l
  | move m kids =>
    cases e : m.open T x <;> simp only [caseHalves, Case.check, e] at l r ⊢
    · contradiction
    · exact zipAll_cut n _ _ l r

def decidedHalves (n : Nat) (T : Tables) (rs : List Frame) (i : Nat) : Bool × Bool :=
  match nth rs i with
  | none => (true, true)
  | some r => caseHalves n T
    (fun x _ => known x.cube (sev (T r.table) x.cube budget [r.pat] (.call r.f [.var 0])))
    (deep - 1) ⟨r.cube, []⟩ r.tree

theorem decided_halves (n : Nat) {T rs i} (l : (decidedHalves n T rs i).1 = true)
    (r : (decidedHalves n T rs i).2 = true) : decided T rs i (i + 1) = true := by
  induction rs generalizing i with
  | nil => rfl
  | cons a rs ih =>
    cases i with
    | zero =>
      simp only [decided, Bool.and_eq_true]
      simp only [decidedHalves, nth] at l r
      exact ⟨caseHalves_sound l r, decided_none⟩
    | succ i => exact ih l r

theorem decided_join {T : Tables} : ∀ {rs a b d}, decided T rs a b = true → decided T rs b d = true →
    decided T rs a d = true
  | [], _, _, _, _, _ => rfl
  | _ :: _, _, _, 0, _, _ => decided_none
  | _ :: _, 0, 0, _ + 1, _, r => r
  | _ :: _, 0, _ + 1, _ + 1, l, r => by
    simp only [decided, Bool.and_eq_true] at *
    exact ⟨l.1, decided_join l.2 r⟩
  | _ :: _, _ + 1, 0, _ + 1, _, r => by
    simp only [decided, Bool.and_eq_true] at *
    exact decided_join decided_none r.2
  | _ :: _, _ + 1, _ + 1, _ + 1, l, r => by
    simp only [decided] at *
    exact decided_join l r

theorem decided_all {T : Tables} : ∀ {rs}, decided T rs 0 rs.length = true → ∀ r ∈ rs, Frame.decides T r = true
  | [], _, _, m => by cases m
  | _ :: _, h, _, m => by
    simp only [List.length_cons, decided, Bool.and_eq_true] at h
    cases m with
    | head => exact h.1
    | tail _ m => exact decided_all h.2 _ m

theorem framed_all {T : Tables} {h : Hint} {rs} (all : decided T rs 0 rs.length = true)
    (within : rs.all (Frame.placed h) = true) : Framed T h rs :=
  fun r m => ⟨decided_all all r m, List.all_eq_true.mp within r m⟩

/-- Every branch of action `i` enters the invariant. Of the certificates that fill its holes,
the parts from `p` to `q` of the groups from `a` to `b` are checked. -/
def startRun (c : Context) (h : Hint) (i : Nat) (frames : List Frame) (cert : Cert Landing)
    (subs : Subs Landing) (a b p q : Nat) : Bool :=
  let T := tables c.base.prog h
  check T (lands c h frames) (filled T (lands c h frames) subs a b p q) deep nothing [] budget [] (.call i []) cert

/-- Both. `subs` are the certificates for the holes of `cert`. -/
def startCheck (c : Context) (h : Hint) (i : Nat) (frames : List Frame) (cert : Cert Landing)
    (pick : List Pick) (subs : Subs Landing := []) : Bool :=
  startRest c i pick && (decided (tables c.base.prog h) frames 0 frames.length && (frames.all (Frame.placed h) &&
    startRun c h i frames cert subs 0 subs.length 0 (longest subs)))

theorem startRun_groups {c h i frames cert subs a b d p q} (l : startRun c h i frames cert subs a b p q = true)
    (r : startRun c h i frames cert subs b d p q = true) : startRun c h i frames cert subs a d p q = true :=
  check_meet groups_join l r

theorem startRun_parts {c h i frames cert subs a b p q r}
    (l : startRun c h i frames cert subs a b p q = true) (m : startRun c h i frames cert subs a b q r = true) :
    startRun c h i frames cert subs a b p r = true := check_meet parts_join l m

theorem startCheck_of {c h i frames cert pick subs n m k} (rest : startRest c i pick = true)
    (all : decided (tables c.base.prog h) frames 0 k = true) (run : startRun c h i frames cert subs 0 n 0 m = true)
    (sizes : (Nat.beq frames.length k && (Nat.beq subs.length n && (Nat.beq (longest subs) m &&
      frames.all (Frame.placed h)))) = true) :
    startCheck c h i frames cert pick subs = true := by
  simp only [Bool.and_eq_true] at sizes
  obtain ⟨a, b, d, within⟩ := sizes
  cases Nat.eq_of_beq_eq_true a
  cases Nat.eq_of_beq_eq_true b
  cases Nat.eq_of_beq_eq_true d
  simp only [startCheck, Bool.and_eq_true]
  exact ⟨rest, all, within, run⟩

theorem init_sound {c : Context} {h : Hint} {i frames cert pick subs}
    (ok : startCheck c h i frames cert pick subs = true) :
    ∃ raw, Loads.initial c.base.prog i = .done raw false ∧ raw ≠ [] ∧
      (∀ v ∈ raw, Enters c (h.Inv (tables c.base.prog h)) none v) ∧
      ∃ v ∈ raw, c.lets none v = .ok true := by
  simp only [startCheck, startRest, Bool.and_eq_true] at ok
  obtain ⟨path, all, within, cover⟩ := ok
  have good := filled_sound (Q := Enters c (h.Inv (tables c.base.prog h)) none) (lands_sound (fun _ => Context.lets_none) (framed_all all within))
    (nothing_valid (ρ := fun _ => .bool false)) cover
  obtain ⟨raw, ran, each⟩ := good
  change run c.base.prog budget [] (.call i []) = _ at ran
  split at path <;> try contradiction
  rename_i s f
  split at path <;> try contradiction
  rename_i v k
  have sat : nothing.cube.Sat fun _ => .bool false := (nothing_valid (T := tables c.base.prog h)).sat
  obtain ⟨w, m, e⟩ := follow_sound (p := c.base.prog) sat f raw false ran
  have e : w = v := Eq.trans e (known_sound sat k)
  subst e
  refine ⟨raw, ran, List.ne_nil_of_mem m, each, w, m, ?_⟩
  unfold holds at path
  split at path
  · assumption
  · cases path

/-! ## A context without its starts -/

open Lean Elab in
/-- The context that `readC` gives, without starts. `init` is not run: `readCR` gets a run that
answers at once. `AroundC` checks the rest. -/
elab "contextStub% " path:str model:str : term => do
  match Loads.readCR (fun _ _ => .done [.bool false] false) (← graphFile path.getString) model.getString with
  | .ok c => pure (toExpr { c with base := { c.base with starts := [] } })
  | .error _ => throwError "the model does not load"

end F0.V11.Sym
