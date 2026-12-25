import V11Past
import V11TemporalCert

/-!
# Checking properties of the past and deadlines

The states, the steps, the lassos and the trees are those of `V11TemporalCert`, and so is the evaluator. This file adds
what a certificate says beside them:

- for a property of the past, the histories with which each state is reached (`recalls`). A history has one bit for
  each part of the formula. The kernel computes the first one at each start and the next one along each step and each
  stutter, and must find it at the state that the step goes to. So two histories at one state are two entries;
- for a deadline, how many changes are left at each state before the goal (`dues`), and the bound that this is for;
- for a property that fails, a lasso and the place where it does (`misses`).
-/

namespace F0.V11
open SourceSem (Res)
open F0.Canonical (Coverage)

/-! ## Histories -/

/-- The value of a formula now, with those of its parts. -/
inductive Memo where
  | leaf
  | node (now : Bool) (left right : Memo)
  deriving DecidableEq, Inhabited

def Memo.now : Memo → Bool
  | .leaf => false
  | .node b _ _ => b

def Memo.left : Memo → Memo
  | .leaf => .leaf
  | .node _ l _ => l

def Memo.right : Memo → Memo
  | .leaf => .leaf
  | .node _ _ r => r

def Memo.same : Memo → Memo → Bool
  | .leaf, .leaf => true
  | .node a l r, .node b l' r' => a == b && l.same l' && r.same r'
  | _, _ => false

theorem Memo.same_eq : ∀ {a b : Memo}, a.same b = true → a = b
  | .leaf, .leaf, _ => rfl
  | .node a l r, .node b l' r', h => by
    simp only [Memo.same, Bool.and_eq_true, beq_iff_eq] at h
    rw [h.1.1, same_eq h.1.2, same_eq h.2]
  | .leaf, .node .., h => by cases h
  | .node .., .leaf, h => by cases h

/-- The history of a formula at the start of a behavior. `A` has the atoms there. -/
def Past.first (A : Nat → Bool) : Past Nat → Memo
  | .atom i => .node (A i) .leaf .leaf
  | .not p => .node (!(p.first A).now) (p.first A) .leaf
  | .and p q => .node ((p.first A).now && (q.first A).now) (p.first A) (q.first A)
  | .or p q => .node ((p.first A).now || (q.first A).now) (p.first A) (q.first A)
  | .implies p q => .node (!(p.first A).now || (q.first A).now) (p.first A) (q.first A)
  | .once p | .historically p => .node (p.first A).now (p.first A) .leaf
  | .since p q => .node (q.first A).now (p.first A) (q.first A)
  | .prevDistinct p => .node false (p.first A) .leaf
  | .previously p => .node false (p.first A) .leaf
  | .weakPreviously p => .node true (p.first A) .leaf

/-- The history after one more step. `A` has the atoms after it, and `same` says whether it leaves the state as it is. -/
def Past.next (A : Nat → Bool) (same : Bool) : Past Nat → Memo → Memo
  | .atom i, _ => .node (A i) .leaf .leaf
  | .not p, m => .node (!(p.next A same m.left).now) (p.next A same m.left) .leaf
  | .and p q, m => .node ((p.next A same m.left).now && (q.next A same m.right).now) (p.next A same m.left)
      (q.next A same m.right)
  | .or p q, m => .node ((p.next A same m.left).now || (q.next A same m.right).now) (p.next A same m.left)
      (q.next A same m.right)
  | .implies p q, m => .node (!(p.next A same m.left).now || (q.next A same m.right).now) (p.next A same m.left)
      (q.next A same m.right)
  | .once p, m => .node ((p.next A same m.left).now || m.now) (p.next A same m.left) .leaf
  | .historically p, m => .node ((p.next A same m.left).now && m.now) (p.next A same m.left) .leaf
  | .since p q, m => .node ((q.next A same m.right).now || ((p.next A same m.left).now && m.now))
      (p.next A same m.left) (q.next A same m.right)
  | .prevDistinct p, m => .node (if same then m.now else m.left.now) (p.next A same m.left) .leaf
  | .previously p, m | .weakPreviously p, m => .node m.left.now (p.next A same m.left) .leaf

/-- The history at each place of a behavior. -/
def Past.memo (A : Nat → V → Bool) (σ : Nat → V) (p : Past Nat) : Nat → Memo
  | 0 => p.first (A · (σ 0))
  | n + 1 => p.next (A · (σ (n + 1))) ((σ n).same (σ (n + 1))) (p.memo A σ n)

section Memos
variable {A : Nat → V → Bool} {σ : Nat → V}

theorem memo_not {p} : ∀ n, (Past.not p).memo A σ n = .node (!(p.memo A σ n).now) (p.memo A σ n) .leaf
  | 0 => rfl
  | n + 1 => by simp only [Past.memo, memo_not n, Past.next, Memo.left]

theorem memo_and {p q} : ∀ n, (Past.and p q).memo A σ n =
    .node ((p.memo A σ n).now && (q.memo A σ n).now) (p.memo A σ n) (q.memo A σ n)
  | 0 => rfl
  | n + 1 => by simp only [Past.memo, memo_and n, Past.next, Memo.left, Memo.right]

theorem memo_or {p q} : ∀ n, (Past.or p q).memo A σ n =
    .node ((p.memo A σ n).now || (q.memo A σ n).now) (p.memo A σ n) (q.memo A σ n)
  | 0 => rfl
  | n + 1 => by simp only [Past.memo, memo_or n, Past.next, Memo.left, Memo.right]

theorem memo_implies {p q} : ∀ n, (Past.implies p q).memo A σ n =
    .node (!(p.memo A σ n).now || (q.memo A σ n).now) (p.memo A σ n) (q.memo A σ n)
  | 0 => rfl
  | n + 1 => by simp only [Past.memo, memo_implies n, Past.next, Memo.left, Memo.right]

theorem memo_once {p} : ∀ n, ((Past.once p).memo A σ n).left = p.memo A σ n
  | 0 => rfl
  | n + 1 => by
    show p.next _ _ ((Past.once p).memo A σ n).left = _
    rw [memo_once n]
    rfl

theorem memo_historically {p} : ∀ n, ((Past.historically p).memo A σ n).left = p.memo A σ n
  | 0 => rfl
  | n + 1 => by
    show p.next _ _ ((Past.historically p).memo A σ n).left = _
    rw [memo_historically n]
    rfl

theorem memo_prevDistinct {p} : ∀ n, ((Past.prevDistinct p).memo A σ n).left = p.memo A σ n
  | 0 => rfl
  | n + 1 => by
    show p.next _ _ ((Past.prevDistinct p).memo A σ n).left = _
    rw [memo_prevDistinct n]
    rfl

theorem memo_previously {p} : ∀ n, ((Past.previously p).memo A σ n).left = p.memo A σ n
  | 0 => rfl
  | n + 1 => by
    show p.next _ _ ((Past.previously p).memo A σ n).left = _
    rw [memo_previously n]
    rfl

theorem memo_weakPreviously {p} : ∀ n, ((Past.weakPreviously p).memo A σ n).left = p.memo A σ n
  | 0 => rfl
  | n + 1 => by
    show p.next _ _ ((Past.weakPreviously p).memo A σ n).left = _
    rw [memo_weakPreviously n]
    rfl

theorem memo_since {p q} : ∀ n, ((Past.since p q).memo A σ n).left = p.memo A σ n ∧
    ((Past.since p q).memo A σ n).right = q.memo A σ n
  | 0 => ⟨rfl, rfl⟩
  | n + 1 => by
    show p.next _ _ ((Past.since p q).memo A σ n).left = _ ∧ q.next _ _ ((Past.since p q).memo A σ n).right = _
    rw [(memo_since n).1, (memo_since n).2]
    exact ⟨rfl, rfl⟩

/-- **The history says what the past was.** -/
theorem memo_sat {P : Nat → V → Prop} (same : ∀ i v, A i v = true ↔ P i v) : ∀ (p : Past Nat) (n : Nat),
    (p.memo A σ n).now = true ↔ p.Sat P σ n
  | .atom i, 0 | .atom i, _ + 1 => same _ _
  | .not p, n => by
    rw [memo_not, Memo.now, Bool.not_eq_true', ← Bool.not_eq_true, memo_sat same p n, Past.Sat]
  | .and p q, n => by
    rw [memo_and, Memo.now, Bool.and_eq_true, memo_sat same p n, memo_sat same q n, Past.Sat]
  | .or p q, n => by
    rw [memo_or, Memo.now, Bool.or_eq_true, memo_sat same p n, memo_sat same q n, Past.Sat]
  | .implies p q, n => by
    rw [memo_implies, Memo.now, Past.Sat, ← memo_sat same p n, ← memo_sat same q n]
    cases (p.memo A σ n).now <;> simp
  | .once p, 0 => by
    show (p.memo A σ 0).now = true ↔ _
    rw [memo_sat same p 0]
    exact ⟨fun h => ⟨0, Nat.le_refl 0, h⟩, fun ⟨m, le, h⟩ => Nat.le_zero.mp le ▸ h⟩
  | .once p, n + 1 => by
    have now := memo_sat same p (n + 1)
    have before := memo_sat same (.once p) n
    rw [Past.memo] at now
    rw [Past.memo, Past.next, memo_once, Memo.now, Bool.or_eq_true, now, before]
    constructor
    · rintro (h | ⟨m, le, h⟩)
      · exact ⟨n + 1, Nat.le_refl _, h⟩
      · exact ⟨m, by omega, h⟩
    · rintro ⟨m, le, h⟩
      rcases Nat.lt_or_eq_of_le le with lt | rfl
      · exact .inr ⟨m, by omega, h⟩
      · exact .inl h
  | .historically p, 0 => by
    show (p.memo A σ 0).now = true ↔ _
    rw [memo_sat same p 0]
    exact ⟨fun h m le => Nat.le_zero.mp le ▸ h, fun h => h 0 (Nat.le_refl 0)⟩
  | .historically p, n + 1 => by
    have now := memo_sat same p (n + 1)
    have before := memo_sat same (.historically p) n
    rw [Past.memo] at now
    rw [Past.memo, Past.next, memo_historically, Memo.now, Bool.and_eq_true, now, before]
    constructor
    · rintro ⟨h, all⟩ m le
      rcases Nat.lt_or_eq_of_le le with lt | rfl
      · exact all m (by omega)
      · exact h
    · exact fun h => ⟨h _ (Nat.le_refl _), fun m le => h m (by omega)⟩
  | .since p q, 0 => by
    show (q.memo A σ 0).now = true ↔ _
    rw [memo_sat same q 0]
    exact ⟨fun h => ⟨0, Nat.le_refl 0, h, fun i a b => by omega⟩, fun ⟨m, le, h, _⟩ => Nat.le_zero.mp le ▸ h⟩
  | .since p q, n + 1 => by
    have holds := memo_sat same p (n + 1)
    have now := memo_sat same q (n + 1)
    have before := memo_sat same (.since p q) n
    rw [Past.memo] at holds now
    rw [Past.memo, Past.next, (memo_since n).1, (memo_since n).2, Memo.now, Bool.or_eq_true, Bool.and_eq_true, holds,
      now, before]
    constructor
    · rintro (h | ⟨h, m, le, sat, all⟩)
      · exact ⟨n + 1, Nat.le_refl _, h, fun i a b => by omega⟩
      · refine ⟨m, by omega, sat, fun i a b => ?_⟩
        rcases Nat.lt_or_eq_of_le b with lt | rfl
        · exact all i a (by omega)
        · exact h
    · rintro ⟨m, le, sat, all⟩
      rcases Nat.lt_or_eq_of_le le with lt | rfl
      · exact .inr ⟨all _ lt (Nat.le_refl _), m, by omega, sat, fun i a b => all i a (by omega)⟩
      · exact .inl sat
  | .prevDistinct p, 0 => by
    show false = true ↔ _
    exact ⟨(nomatch ·), fun ⟨m, lt, _⟩ => by omega⟩
  | .prevDistinct p, n + 1 => by
    rw [Past.memo, Past.next, memo_prevDistinct, Memo.now]
    by_cases e : (σ n).same (σ (n + 1)) = true
    · rw [ite_eq_left e, memo_sat same (.prevDistinct p) n, Past.prevDistinct_stutter (same_iff.mp e).symm]
    · rw [ite_eq_right e, memo_sat same p n]
      have ne : σ n ≠ σ (n + 1) := fun h => e (same_iff.mpr h)
      constructor
      · intro h
        refine ⟨n, Nat.lt_succ_self n, ne, fun i a b => ?_, h⟩
        rw [show i = n + 1 by omega]
      · rintro ⟨m, lt, _, run, sat⟩
        by_cases le : m = n
        · exact le ▸ sat
        · exact (ne (run n (by omega) (by omega))).elim
  | .previously p, 0 => by
    show false = true ↔ _
    exact ⟨(nomatch ·), fun h => (Past.previously_first.1 h).elim⟩
  | .previously p, n + 1 => by
    rw [Past.memo, Past.next, memo_previously, Memo.now, memo_sat same p n, Past.previously_later.1]
  | .weakPreviously p, 0 => by
    show true = true ↔ _
    exact ⟨fun _ => Past.previously_first.2, fun _ => rfl⟩
  | .weakPreviously p, n + 1 => by
    rw [Past.memo, Past.next, memo_weakPreviously, Memo.now, memo_sat same p n, Past.previously_later.2]

end Memos

/-- The histories with which each state is reached. -/
abbrev Histories := Map (List Memo)

def Histories.has (hs : Histories) (v : V) (m : Memo) : Bool :=
  match hs.find v with
  | some ms => ms.any m.same
  | none => false

theorem Histories.has_mem {hs : Histories} {v m} (h : hs.has v m = true) : ∃ ms, (v, ms) ∈ hs.toList ∧ m ∈ ms := by
  unfold Histories.has at h
  split at h
  · rename_i ms found
    obtain ⟨x, hx, e⟩ := List.any_eq_true.mp h
    exact ⟨ms, Map.mem_of_find found, Memo.same_eq e ▸ hx⟩
  · cases h

/-- Each start has its first history. Each history of a state is one where the formula is true, and has the one that
follows it at every state that a step goes to, and at the state itself. -/
def recalls (p : Program) (A : Nat → V → Bool) (f : Past Nat) (hs : Histories) : Bool :=
  (p.starts.all fun v => hs.has v (f.first (A · v))) &&
  hs.toList.all fun (v, ms) => (ms.all (·.now)) && (v :: legal.steps p v).all fun w =>
    ms.all fun m => hs.has w (f.next (A · w) (v.same w) m)

theorem recalls_sound {p : Program} {A f hs} (h : recalls p A f hs = true) {σ} (b : p.Behaves σ) :
    ∀ n, (f.memo A σ n).now = true := by
  simp only [recalls, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨first, each⟩ := h
  have inside : ∀ n, ∃ ms, (σ n, ms) ∈ hs.toList ∧ f.memo A σ n ∈ ms := by
    intro n
    induction n with
    | zero => exact Histories.has_mem (first _ b.1)
    | succ n ih =>
      obtain ⟨ms, mem, m⟩ := ih
      refine Histories.has_mem ((each _ mem).2 (σ (n + 1)) ?_ _ m)
      rcases b.2 n with same | step
      · exact same ▸ List.mem_cons_self
      · exact List.mem_cons_of_mem _ (mem_steps_iff.mpr step)
  intro n
  obtain ⟨ms, mem, m⟩ := inside n
  exact (each _ mem).1 _ m

/-! ## Deadlines -/

/-- The value of a formula about one state. -/
def Form.now (A : Nat → Bool) : Form Nat → Bool
  | .atom i => A i
  | .not p => !p.now A
  | .and p q => p.now A && q.now A
  | .or p q => p.now A || q.now A
  | .implies p q => !p.now A || q.now A
  | .always _ | .eventually _ | .leadsTo _ _ => false

theorem Form.now_sat {A : Nat → V → Bool} {P : Nat → V → Prop} (same : ∀ i v, A i v = true ↔ P i v) {σ n} :
    ∀ {f : Form Nat}, f.still = true → (f.now (A · (σ n)) = true ↔ f.Sat P σ n)
  | .atom i, _ => same _ _
  | .not p, h => by
    rw [Form.now, Bool.not_eq_true', ← Bool.not_eq_true, now_sat same (f := p) h, Form.Sat]
  | .and p q, h => by
    simp only [Form.still, Bool.and_eq_true] at h
    rw [Form.now, Bool.and_eq_true, now_sat same h.1, now_sat same h.2, Form.Sat]
  | .or p q, h => by
    simp only [Form.still, Bool.and_eq_true] at h
    rw [Form.now, Bool.or_eq_true, now_sat same h.1, now_sat same h.2, Form.Sat]
  | .implies p q, h => by
    simp only [Form.still, Bool.and_eq_true] at h
    rw [Form.now, Form.Sat, ← now_sat same h.1, ← now_sat same h.2]
    cases p.now (A · (σ n)) <;> simp

theorem changed_split {σ n i} : ∀ {j}, changed σ n (i + j) = changed σ n i + changed σ (n + i) j
  | 0 => rfl
  | j + 1 => by
    show changed σ n (i + j) + _ = _
    rw [changed_split (j := j)]
    simp only [changed, Nat.add_eq, Nat.add_assoc]

theorem changed_mono {σ n i j} (h : i ≤ j) : changed σ n i ≤ changed σ n j := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [changed_split]
  omega

theorem changed_still {σ n} : ∀ {i}, (∀ j, j ≤ i → σ (n + j) = σ n) → changed σ n i = 0
  | 0, _ => rfl
  | i + 1, h => by
    rw [changed_stutter ((h (i + 1) (Nat.le_refl _)).trans (h i (by omega)).symm)]
    exact changed_still fun j le => h j (by omega)

/-- A run that goes on leaves a state from which a step changes it. -/
theorem Program.Progresses.leaves {p : Program} {σ n} (h : p.Progresses σ) (go : ¬ ∀ w ∈ p.edges (σ n), w = σ n) :
    ∃ i, (∀ j, j ≤ i → σ (n + j) = σ n) ∧ σ (n + i + 1) ≠ σ n := by
  refine Classical.byContradiction fun no => ?_
  have stays : ∀ i, ∀ j, j ≤ i → σ (n + j) = σ n := by
    intro i
    induction i with
    | zero => exact fun j le => by rw [Nat.le_zero.mp le, Nat.add_zero]
    | succ i ih =>
      intro j le
      rcases Nat.lt_or_eq_of_le le with lt | rfl
      · exact ih j (by omega)
      · exact Classical.byContradiction fun ne => no ⟨i, ih, ne⟩
  obtain ⟨m, le, h⟩ := h n
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le le
  have here := stays d d (Nat.le_refl _)
  rcases h with h | h
  · exact h ((stays (d + 1) (d + 1) (Nat.le_refl _)).trans here.symm)
  · rw [here] at h
    exact go h

/-- What a search gives for a deadline that is kept. -/
structure Deadline where
  /-- The bound that this is for. The kernel compares it with the one of the source. -/
  changes : Nat
  /-- How many changes are left at a state, at most, before the goal. -/
  left : Map Nat

/-- The goal is reached at `v`, or some step changes the state, and each that does goes where fewer are left. -/
def meets (p : Program) (Q : V → Bool) (left : Map Nat) (v : V) (n : Nat) : Bool :=
  Q v || (!((legal.steps p v).all (·.same v)) && (legal.steps p v).all fun w => w.same v ||
    match left.find w with | some r => Nat.blt r n | none => false)

def dues (p : Program) (P Q : V → Bool) (k : Nat) (all : Tree) (d : Deadline) : Bool :=
  Nat.beq d.changes k &&
  (all.every fun v => !P v || match d.left.find v with | some r => Nat.ble r d.changes | none => false) &&
  d.left.toList.all fun x => meets p Q d.left x.1 x.2

theorem meets_sound {p : Program} {Q left σ} (h : ∀ x ∈ left.toList, meets p Q left x.1 x.2 = true) (runs : p.Runs σ)
    (goes : p.Progresses σ) : ∀ b r n, r ≤ b → left.find (σ n) = some r →
      ∃ i, changed σ n i ≤ r ∧ Q (σ (n + i)) = true := by
  intro b
  induction b with
  | zero =>
    intro r n le found
    have m := h _ (Map.mem_of_find found)
    simp only [meets, Bool.or_eq_true, Bool.and_eq_true] at m
    rcases m with goal | ⟨some_, each⟩
    · exact ⟨0, Nat.zero_le _, goal⟩
    · refine (Bool.eq_false_iff.mp ((Bool.not_eq_true' _).mp some_) (List.all_eq_true.mpr fun w hw => ?_)).elim
      rcases Bool.or_eq_true _ _ |>.mp (List.all_eq_true.mp each w hw) with s | s
      · exact s
      · split at s
        · have := Nat.blt_eq.mp s
          omega
        · cases s
  | succ b ih =>
    intro r n le found
    have m := h _ (Map.mem_of_find found)
    simp only [meets, Bool.or_eq_true, Bool.and_eq_true] at m
    rcases m with goal | ⟨some_, each⟩
    · exact ⟨0, Nat.zero_le _, goal⟩
    · have go : ¬ ∀ w ∈ p.edges (σ n), w = σ n := fun none =>
        Bool.eq_false_iff.mp ((Bool.not_eq_true' _).mp some_) (List.all_eq_true.mpr fun w hw =>
          same_iff.mpr (none w (mem_steps_iff.mp hw)))
      obtain ⟨i, stays, leaves⟩ := goes.leaves go
      have here := stays i (Nat.le_refl _)
      have step : σ (n + i + 1) ∈ p.edges (σ n) := by
        rcases runs (n + i) with same | step
        · exact (leaves (same.trans here)).elim
        · exact here ▸ step
      have s := List.all_eq_true.mp each _ (mem_steps_iff.mpr step)
      rw [Bool.or_eq_true, same_iff] at s
      rcases s with s | s
      · exact (leaves s).elim
      · split at s
        · rename_i r' next
          have lt := Nat.blt_eq.mp s
          obtain ⟨j, few, goal⟩ := ih r' (n + i + 1) (by omega) next
          refine ⟨i + 1 + j, ?_, by rw [← Nat.add_assoc, ← Nat.add_assoc]; exact goal⟩
          rw [changed_split, changed_change (fun e => leaves (e.trans here)), changed_still stays, ← Nat.add_assoc]
          omega
        · cases s

theorem dues_sound {p : Program} {P Q k all d} (h : dues p P Q k all d = true)
    (reached : ∀ v, Reached p v → all.Mem v) {σ} (b : p.Behaves σ) (goes : p.Progresses σ) :
    ∀ n, P (σ n) = true → ∃ i, changed σ n i ≤ k ∧ Q (σ (n + i)) = true := by
  simp only [dues, Bool.and_eq_true] at h
  obtain ⟨⟨bound, starts⟩, each⟩ := h
  intro n trigger
  have := Tree.every_mem starts (reached _ (b.reached n))
  rw [trigger] at this
  simp only [Bool.not_true, Bool.false_or] at this
  split at this
  · rename_i r found
    have le := Nat.ble_eq.mp this
    obtain ⟨i, few, goal⟩ := meets_sound (List.all_eq_true.mp each) b.2 goes r r n (Nat.le_refl _) found
    exact ⟨i, Nat.le_trans few (Nat.eq_of_beq_eq_true bound ▸ le), goal⟩
  · cases this

/-! ## A property that holds -/

def JudgedP.reads (j : JudgedP) (i : Nat) (v : V) : Bool :=
  match j.truth i v with | .ok b => b | _ => false

theorem JudgedP.reads_iff {j : JudgedP} {i v} : j.reads i v = true ↔ j.truth i v = .ok true := by
  unfold JudgedP.reads
  split
  · rename_i b e
    rw [e]
    simp
  · rename_i no
    simp only [Bool.false_eq_true, false_iff]
    exact no true

/-- Every atom has a meaning at `v`. -/
def JudgedP.answered (j : JudgedP) (v : V) : Bool := j.form.atoms.all fun i => isOk (j.truth i v)

theorem JudgedP.answered_iff {j : JudgedP} {v} : j.answered v = true ↔ j.Answers v := by
  simp only [JudgedP.answered, List.all_eq_true, isOk_iff, JudgedP.Answers]

/-- What a search gives for a property that holds. -/
inductive Kept where
  | past (hs : Histories)
  | due (d : Deadline)

/-- Does the certificate prove the formula? One of the other kind never does. -/
def Timed.kept (p : Program) (A : Nat → V → Bool) (all : Tree) : Timed Nat → Kept → Bool
  | .always f, .past hs => recalls p A f hs
  | .within k f g, .due d => f.still && g.still && dues p (fun v => f.now (A · v)) (fun v => g.now (A · v)) k all d
  | _, _ => false

theorem holdsP_of {c : PastContext} {j all x} (reached : ∀ v, Reached c.base v → all.Mem v)
    (answers : all.every j.answered = true) (kept : j.form.kept c.base j.reads all x = true) : c.Holds j := by
  refine ⟨fun v r => JudgedP.answered_iff.mp (Tree.every_mem answers (reached v r)), fun σ b about => ?_⟩
  have same : ∀ i v, j.reads i v = true ↔ j.truth i v = .ok true := fun _ _ => JudgedP.reads_iff
  unfold JudgedP.Sat
  generalize j.form = f at kept about
  cases f with
  | always p => cases x with
    | past hs => exact fun n => (memo_sat same p n).mp (recalls_sound kept b n)
    | due _ => cases kept
  | within k p q => cases x with
    | past _ => cases kept
    | due d =>
      simp only [Timed.kept, Bool.and_eq_true] at kept
      obtain ⟨⟨hp, hq⟩, kept⟩ := kept
      intro n trigger
      obtain ⟨i, few, goal⟩ := dues_sound kept reached b about n ((Form.now_sat same hp).mpr trigger)
      exact ⟨i, few, (Form.now_sat same hq).mp goal⟩

/-- The property at a place that is judged here. -/
def PastContext.at_ (c : PastContext) (k : Occurrence) : Option JudgedP := c.judged.find? fun j => decide (j.at_ = k)

theorem PastContext.at_some {c : PastContext} {k j} (h : c.at_ k = some j) : j ∈ c.judged ∧ j.at_ = k :=
  ⟨List.mem_of_find?_eq_some h, by simpa using List.find?_some h⟩

def provesP (c : PastContext) (k : Occurrence) (all : Tree) (x : Kept) : Bool :=
  match c.at_ k with
  | none => false
  | some j => all.every j.answered && j.form.kept c.base j.reads all x

/-- **One more property holds**, for any proof that `all` has every reachable state. Start with `safeP_nil` and what
`SafeT` says of the model. -/
theorem holdsP_in {g m scope c ks ps k all x} (bound : BoundP g m scope c) (older : SafeP g m scope ks ps)
    (reached : ∀ v, Reached c.base v → all.Mem v) (h : provesP c k all x = true) : SafeP g m scope ks (k :: ps) := by
  obtain ⟨d, b, safe, holds⟩ := older
  cases Except.ok.inj (bound.1.symm.trans b.1)
  refine ⟨c, bound, safe, fun i mem => ?_⟩
  rcases List.mem_cons.mp mem with rfl | mem
  · unfold provesP at h
    split at h
    · cases h
    · rename_i j e
      obtain ⟨mem, place⟩ := PastContext.at_some e
      simp only [Bool.and_eq_true] at h
      exact ⟨j, mem, place, holdsP_of reached h.1 h.2⟩
  · exact holds i mem

/-- The same for a search tree with every start and every step. -/
theorem holdsP {g m scope c ks ps k all x} (bound : BoundP g m scope c) (older : SafeP g m scope ks ps)
    (starts : c.base.starts.all all.has = true) (body : Clean c.base all all) (h : provesP c k all x = true) :
    SafeP g m scope ks (k :: ps) :=
  holdsP_in bound older (reached_mem starts body) h

/-- The start of such a proof: the states, the starts and the steps, for a model without step properties. -/
theorem closedP {g m scope c all} (bound : BoundP g m scope c)
    (free : c.older.refined.steps.context.constraints = [] ∧ c.older.refined.steps.properties = [])
    (starts : c.base.starts.all all.has = true) (body : Clean c.base all all)
    (first : opensAll c.older.refined = true) (refines : Refines c.older.refined all all) : SafeP g m scope [] [] :=
  (safeP_nil bound).mpr ((safeT_nil (boundT_of_boundP bound)).mpr
    (closedR (boundR_of_boundT (boundT_of_boundP bound)) free starts body first refines))

/-- **No certificate proves a property that has a lasso against it**, whatever the certificate says. -/
theorem refusesP {g m scope scope' c ks ps k l all x} (bound : BoundP g m scope c) (older : SafeP g m scope ks ps)
    (starts : c.base.starts.all all.has = true) (body : Clean c.base all all) (bad : ViolationP g m scope' k l) :
    provesP c k all x = false :=
  Bool.eq_false_iff.mpr fun h => exclusiveP (holdsP bound older starts body h) List.mem_cons_self bad

/-- The property has a predicate without a value at a start of the model. -/
def faultsP (c : PastContext) (k : Occurrence) (v : V) : Bool :=
  mem v c.base.starts && match c.at_ k with | some j => !j.answered v | none => false

theorem faultsP_sound {c : PastContext} {k v} (h : faultsP c k v = true) :
    ∃ j ∈ c.judged, j.at_ = k ∧ ¬ c.Holds j := by
  simp only [faultsP, Bool.and_eq_true] at h
  obtain ⟨start, h⟩ := h
  split at h
  · rename_i j e
    obtain ⟨mem, place⟩ := PastContext.at_some e
    refine ⟨j, mem, place, PastContext.unanswered (.start (mem_iff.mp start)) fun a => ?_⟩
    rw [JudgedP.answered_iff.mpr a] at h
    cases h
  · cases h

/-! ## A property that fails -/

/-- Where a property fails on a lasso: the place, and for a deadline how many places from there show it. -/
structure Miss where
  at_ : Nat
  far : Nat

/-- The run goes on: its loop changes the state, or has a state that no step changes. -/
def goesOn (p : Program) (l : Loop V) : Bool :=
  (l.steps.cycle.any fun e => !e.2.same e.1) || l.cycle.any fun v => (legal.steps p v).all (·.same v)

theorem goesOn_sound {p : Program} {l} (h : goesOn p l = true) : p.Progresses l.run := by
  intro n
  rcases Bool.or_eq_true _ _ |>.mp h with h | h
  · obtain ⟨x, hx, ne⟩ := List.any_eq_true.mp h
    obtain ⟨m, le, e⟩ := l.steps.run_often hx n
    rw [Loop.run_steps] at e
    subst e
    exact ⟨m, le, .inl fun e => by simp [e, same_self] at ne⟩
  · obtain ⟨x, hx, dead⟩ := List.any_eq_true.mp h
    obtain ⟨m, le, e⟩ := l.run_often hx n
    subst e
    exact ⟨m, le, .inr fun w hw => same_iff.mp (List.all_eq_true.mp dead w (mem_steps_iff.mpr hw))⟩

/-- Does the property fail at that place? A deadline is missed if the goal is at none of the places up to where more
than `k` changes have passed, or if it is at none of them and nowhere on the loop, which they have reached. -/
def Timed.misses (p : Program) (A : Nat → V → Bool) (l : Loop V) (x : Miss) : Timed Nat → Bool
  | .always f => !(f.memo A l.run x.at_).now
  | .within k f g => f.still && g.still && goesOn p l && f.now (A · (l.run x.at_)) &&
      ((List.range x.far).all fun i => !g.now (A · (l.run (x.at_ + i)))) &&
      (Nat.blt k (changed l.run x.at_ x.far) ||
        (Nat.ble l.stem.length (x.at_ + x.far) && l.cycle.all fun v => !g.now (A · v)))

theorem misses_sound {p : Program} {A l x} {P : Nat → V → Prop} (same : ∀ i v, A i v = true ↔ P i v) {f : Timed Nat}
    (h : f.misses p A l x = true) : f.About p l.run ∧ ¬ f.Sat P l.run := by
  cases f with
  | always f =>
    refine ⟨trivial, fun sat => ?_⟩
    have := (memo_sat same f x.at_).mpr (sat x.at_)
    simp [Timed.misses, this] at h
  | within k f g =>
    simp only [Timed.misses, Bool.and_eq_true] at h
    obtain ⟨⟨⟨⟨⟨hf, hg⟩, goes⟩, trigger⟩, none⟩, far⟩ := h
    refine ⟨goesOn_sound goes, fun sat => ?_⟩
    obtain ⟨i, few, goal⟩ := sat x.at_ ((Form.now_sat same hf).mp trigger)
    have goal := (Form.now_sat same hg).mpr goal
    by_cases lt : i < x.far
    · have := List.all_eq_true.mp none i (List.mem_range.mpr lt)
      simp [goal] at this
    · rcases Bool.or_eq_true _ _ |>.mp far with far | far
      · have := Nat.blt_eq.mp far
        have := changed_mono (σ := l.run) (n := x.at_) (Nat.le_of_not_lt lt)
        omega
      · simp only [Bool.and_eq_true] at far
        have := Nat.ble_eq.mp far.1
        have := List.all_eq_true.mp far.2 _ (l.run_late (n := x.at_ + i) (by omega))
        simp [goal] at this

/-- Is the lasso a behavior of the model on which nothing but the property fails? -/
def PastContext.refutes (c : PastContext) (j : JudgedP) (l : Loop V) (x : Miss) : Bool :=
  mem (l.run 0) c.base.starts && l.states.all (legal.good' c.base) &&
    (match c.older.refined.opens (l.run 0) with | .ok none => true | _ => false) &&
    (l.steps.states.all fun e => c.base.goes e.1 e.2 && c.older.still e.1 e.2) && l.states.all j.answered &&
    j.form.misses c.base j.reads l x

theorem PastContext.refutes_sound {c : PastContext} {j l x} (h : c.refutes j l x = true) : c.Refutes j l.run := by
  simp only [PastContext.refutes, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨⟨start, clean⟩, opens⟩, steps⟩, answers⟩, fails⟩ := h
  have steps : ∀ n, c.base.goes (l.run n) (l.run (n + 1)) = true ∧ c.older.still (l.run n) (l.run (n + 1)) = true :=
    fun n => by
      have := steps _ (l.steps.run_mem n)
      rwa [Loop.run_steps] at this
  obtain ⟨about, fails⟩ := misses_sound (fun _ _ => JudgedP.reads_iff) fails
  refine ⟨⟨mem_iff.mp start, fun n => Program.goes_iff.mp (steps n).1⟩, fun n => good_diagnostic (clean _ (l.run_mem n)),
    ?_, fun n => ?_, fun n => ?_, fun n => JudgedP.answered_iff.mp (answers _ (l.run_mem n)), about, fails⟩
  · split at opens
    · assumption
    · cases opens
  · have := (steps n).2
    simp only [TemporalContext.still, Bool.and_eq_true] at this
    exact StepContext.keeps_iff.mp this.1
  · have := (steps n).2
    simp only [TemporalContext.still, Bool.and_eq_true] at this
    have k := this.2
    split at k
    · assumption
    · cases k

def brokenP (c : PastContext) (k : Occurrence) (l : Loop V) (x : Miss) : Bool :=
  match c.at_ k with | some j => c.refutes j l x | none => false

theorem violationP {g m scope c k l x} (bound : BoundP g m scope c) (h : brokenP c k l x = true) :
    ViolationP g m scope k l := by
  unfold brokenP at h
  split at h
  · rename_i j e
    obtain ⟨mem, place⟩ := PastContext.at_some e
    exact ⟨c, bound, j, mem, place, PastContext.refutes_sound h⟩
  · cases h

end F0.V11
