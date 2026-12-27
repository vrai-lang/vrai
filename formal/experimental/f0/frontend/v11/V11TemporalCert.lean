import V11Temporal
import V11RefineCert

/-!
# Certificates for temporal properties

The kernel checks two things about an infinite behavior, each from finite data:

- that a lasso is a fair behavior of the model that breaks a property (`refutes`). The formula is computed as a
  table of truth values, one for each place of the lasso;
- that every fair behavior satisfies a property (`Proof`). A behavior that breaks it would run forever through
  the product of the states with the truth values of the subformulas. The product is computed here, and
  `Empty` shows that no run through it keeps the fairness and the promises of the formula. With it goes a path
  from each state to a fair loop (`Way`), since a property holds only if the fairness is closed.

Nothing that a search proposes is trusted. No statement depends on this file, and it rests on no other
library: `V11Temporal` has what the results mean.
-/

namespace F0.V11
open F0.Canonical (Coverage)
open Surface (Graph)
open SourceSem (Res)

/-! ## Loops -/

section Loops
variable {α β γ : Type}

def Loop.cycle (l : Loop α) : List α := l.head :: l.tail

theorem Loop.after_stem {h : α} {t} : ∀ {xs : List α} {n}, Loop.after h t xs (xs.length + n) = Loop.after h t [] n
  | [], n => by rw [List.length_nil, Nat.zero_add]
  | x :: xs, n => by
    rw [List.length_cons, show xs.length + 1 + n = (xs.length + n) + 1 by omega, Loop.after]
    exact after_stem

theorem Loop.after_mem {h : α} {t} : ∀ {xs : List α} {n}, Loop.after h t xs n ∈ xs ++ h :: t
  | [], _ => List.getElem_mem _
  | _ :: _, 0 => List.mem_cons_self
  | _ :: _, _ + 1 => List.mem_cons_of_mem _ after_mem

theorem Loop.run_mem (l : Loop α) (n : Nat) : l.run n ∈ l.states := Loop.after_mem

/-- From the stem on, a run stays in the cycle. -/
theorem Loop.run_late (l : Loop α) {n} (h : l.stem.length ≤ n) : l.run n ∈ l.cycle := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [Loop.run, Loop.after_stem]
  exact after_mem

/-- Every state of the cycle comes again and again. -/
theorem Loop.run_often (l : Loop α) {x} (h : x ∈ l.cycle) (n : Nat) : ∃ m, n ≤ m ∧ l.run m = x := by
  obtain ⟨i, lt, e⟩ := List.mem_iff_getElem.mp h
  have lt' : i < l.tail.length + 1 := lt
  refine ⟨l.stem.length + (n * (l.tail.length + 1) + i), ?_, ?_⟩
  · have : n * 1 ≤ n * (l.tail.length + 1) := Nat.mul_le_mul_left _ (by omega)
    omega
  · rw [Loop.run, Loop.after_stem, Loop.after]
    have : (n * (l.tail.length + 1) + i) % (l.tail.length + 1) = i := by
      rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt lt']
    simp only [this]
    exact e

def Loop.map (f : α → β) (l : Loop α) : Loop β := ⟨l.stem.map f, f l.head, l.tail.map f⟩

theorem Loop.after_map {f : α → β} {h t} : ∀ {xs n},
    Loop.after (f h) (t.map f) (xs.map f) n = f (Loop.after h t xs n)
  | [], n => by
    simp only [List.map_nil, Loop.after, ← List.map_cons, List.getElem_map, List.length_map]
  | _ :: _, 0 => rfl
  | _ :: xs, n + 1 => after_map (xs := xs) (n := n)

theorem Loop.run_map {f : α → β} {l : Loop α} {n} : (l.map f).run n = f (l.run n) :=
  Loop.after_map (f := f) (h := l.head) (t := l.tail) (xs := l.stem)

/-- Two sequences of the same shape, place by place. -/
def Loop.zip (f : α → β → γ) (a : Loop α) (b : Loop β) : Loop γ :=
  ⟨List.zipWith f a.stem b.stem, f a.head b.head, List.zipWith f a.tail b.tail⟩

def Loop.Alike (a : Loop α) (b : Loop β) : Prop :=
  a.stem.length = b.stem.length ∧ a.tail.length = b.tail.length

theorem Loop.after_zip {f : α → β → γ} {h h' t t'} (same : t.length = t'.length) : ∀ {xs ys n},
    xs.length = ys.length → Loop.after (f h h') (List.zipWith f t t') (List.zipWith f xs ys) n =
      f (Loop.after h t xs n) (Loop.after h' t' ys n)
  | [], [], n, _ => by
    have len : (List.zipWith f t t').length = t.length := by simp [same]
    simp only [List.zipWith_nil_left, Loop.after, ← List.zipWith_cons_cons, List.getElem_zipWith, len, same]
  | _ :: _, _ :: _, 0, _ => rfl
  | _ :: xs, _ :: ys, n + 1, e => after_zip (xs := xs) (ys := ys) (n := n) same (Nat.succ.inj e)

theorem Loop.run_zip {f : α → β → γ} {a : Loop α} {b : Loop β} (h : a.Alike b) {n} :
    (a.zip f b).run n = f (a.run n) (b.run n) := Loop.after_zip h.2 h.1

/-- Each element of a list with the next one, and the last with `z`. -/
def links (z : α) : List α → List (α × α)
  | [] => []
  | [x] => [(x, z)]
  | x :: y :: rest => (x, y) :: links z (y :: rest)

/-- The steps of the sequence, with the one that closes the loop. -/
def Loop.steps (l : Loop α) : Loop (α × α) :=
  ⟨links l.head l.stem, (l.head, l.tail.headD l.head), links l.head l.tail⟩

theorem links_length {z : α} : ∀ {xs}, (links z xs).length = xs.length
  | [] => rfl
  | [_] => rfl
  | _ :: y :: rest => by simp [links, @links_length z (y :: rest)]

theorem links_get {z : α} : ∀ {xs : List α} {i} (h : i < xs.length),
    (links z xs)[i]'(by rw [links_length]; exact h) = (xs[i], if k : i + 1 < xs.length then xs[i + 1] else z)
  | [_], 0, _ => rfl
  | _ :: _ :: _, 0, _ => by simp [links]
  | _ :: y :: rest, i + 1, h => by
    simp only [links, List.getElem_cons_succ]
    rw [@links_get z (y :: rest) i (Nat.lt_of_succ_lt_succ h)]
    simp

theorem Loop.steps_cycle (l : Loop α) : l.steps.cycle = links l.head l.cycle := by
  unfold Loop.cycle Loop.steps
  cases l.tail <;> rfl

theorem Loop.after_steps {h : α} {t} : ∀ {xs n},
    Loop.after (h, t.headD h) (links h t) (links h xs) n = (Loop.after h t xs n, Loop.after h t xs (n + 1))
  | [], n => by
    have cyc : (h, t.headD h) :: links h t = links h (h :: t) := by cases t <;> rfl
    have lt : n % (t.length + 1) < (h :: t).length := Nat.mod_lt _ (Nat.succ_pos _)
    simp only [links, Loop.after, cyc, links_length]
    rw [links_get lt]
    congr 1
    split
    · rename_i more
      have : (n + 1) % (t.length + 1) = n % (t.length + 1) + 1 := by
        rw [Nat.add_mod]
        by_cases one : t.length = 0
        · simp [one] at more
        · rw [Nat.mod_eq_of_lt (show 1 < t.length + 1 by omega), Nat.mod_eq_of_lt (by simpa using more)]
      simp only [this]
    · rename_i last
      have : (n + 1) % (t.length + 1) = 0 := by
        have eq : n % (t.length + 1) = t.length := by
          simp only [List.length_cons] at last lt
          omega
        rw [← Nat.mod_add_div n (t.length + 1), eq, show t.length + (t.length + 1) * (n / (t.length + 1)) + 1 =
          (t.length + 1) * (n / (t.length + 1) + 1) by rw [Nat.mul_add]; omega, Nat.mul_mod_right]
      simp only [this, List.getElem_cons_zero]
  | [x], 0 => by simp [links, Loop.after]
  | [x], n + 1 => @after_steps h t [] n
  | x :: y :: rest, 0 => rfl
  | x :: y :: rest, n + 1 => @after_steps h t (y :: rest) n

theorem Loop.run_steps (l : Loop α) (n : Nat) : l.steps.run n = (l.run n, l.run (n + 1)) := Loop.after_steps

/-- A trace of the engine and its ending are one lasso, and back. -/
theorem Loop.of_states (l : Loop α) : Loop.of l.states l.ending = some l := by
  obtain ⟨stem, head, tail⟩ := l
  cases tail <;> simp [Loop.of, Loop.states, Loop.ending]

end Loops

/-! ## Truth tables of a formula on a lasso -/

/-- Does it hold from here on? `v` is the answer on the loop. -/
def suffixes (v : Bool) : List Bool → List Bool
  | [] => []
  | b :: bs =>
    let rest := suffixes v bs
    (b && rest.headD v) :: rest

/-- At each place: is it true there and at every later place? -/
def Loop.throughout (l : Loop Bool) : Loop Bool :=
  let v := l.cycle.all id
  ⟨suffixes v l.stem, v, l.tail.map fun _ => v⟩

theorem suffixes_length {v} : ∀ {bs}, (suffixes v bs).length = bs.length
  | [] => rfl
  | b :: bs => by simp [suffixes, @suffixes_length v bs]

theorem after_const {v : Bool} {t : List Bool} {n} : Loop.after v (t.map fun _ => v) [] n = v := by
  have m := @Loop.after_mem _ v (t.map fun _ => v) [] n
  simp only [List.nil_append, List.mem_cons, List.mem_map] at m
  rcases m with e | ⟨_, _, e⟩
  · exact e
  · exact e.symm

theorem after_throughout {h t} : ∀ {bs n},
    Loop.after ((h :: t).all id) (t.map fun _ => (h :: t).all id) (suffixes ((h :: t).all id) bs) n = true ↔
      ∀ m, n ≤ m → Loop.after h t bs m = true
  | [], n => by
    rw [suffixes, after_const, List.all_eq_true]
    constructor
    · intro all m _
      exact all _ (@Loop.after_mem _ h t [] m)
    · intro all x hx
      obtain ⟨m, le, e⟩ := Loop.run_often ⟨[], h, t⟩ hx n
      exact e ▸ all m le
  | b :: bs, 0 => by
    have first : (suffixes ((h :: t).all id) bs).headD ((h :: t).all id) =
        Loop.after ((h :: t).all id) (t.map fun _ => (h :: t).all id) (suffixes ((h :: t).all id) bs) 0 := by
      cases bs with
      | nil => exact after_const.symm
      | cons => rfl
    rw [suffixes, Loop.after, Bool.and_eq_true, first, @after_throughout h t bs 0]
    constructor
    · rintro ⟨now, later⟩ m _
      cases m with
      | zero => exact now
      | succ m => exact later m (Nat.zero_le _)
    · exact fun all => ⟨all 0 (Nat.le_refl _), fun m _ => all (m + 1) (Nat.zero_le _)⟩
  | b :: bs, n + 1 => by
    rw [suffixes, Loop.after, @after_throughout h t bs n]
    constructor
    · intro all m le
      cases m with
      | zero => omega
      | succ m => exact all m (by omega)
    · exact fun all m le => all (m + 1) (by omega)

theorem Loop.run_throughout {l : Loop Bool} {n} : l.throughout.run n = true ↔ ∀ m, n ≤ m → l.run m = true :=
  after_throughout

theorem Loop.throughout_alike {α} {l : Loop Bool} {a : Loop α} (h : l.Alike a) : l.throughout.Alike a :=
  ⟨suffixes_length.trans h.1, by simp [Loop.throughout, h.2]⟩

/-- Is it true at some place from here on? -/
def Loop.sometime (l : Loop Bool) : Loop Bool := (l.map not).throughout.map not

theorem Loop.map_alike {α β γ} {f : α → β} {l : Loop α} {a : Loop γ} (h : l.Alike a) : (l.map f).Alike a := by
  simpa [Loop.Alike, Loop.map] using h

theorem Loop.sometime_alike {α} {l : Loop Bool} {a : Loop α} (h : l.Alike a) : l.sometime.Alike a :=
  Loop.map_alike (Loop.throughout_alike (Loop.map_alike h))

theorem Loop.run_sometime {l : Loop Bool} {n} : l.sometime.run n = true ↔ ∃ m, n ≤ m ∧ l.run m = true := by
  rw [Loop.sometime, Loop.run_map, Bool.not_eq_true', ← Bool.not_eq_true, Loop.run_throughout]
  simp only [Loop.run_map, Bool.not_eq_true', Classical.not_forall, Bool.not_eq_false]
  exact ⟨fun ⟨m, le, e⟩ => ⟨m, le, e⟩, fun ⟨m, le, e⟩ => ⟨m, le, e⟩⟩

/-- The truth value of the formula at each place of the lasso `l`. -/
def Form.table (A : Nat → V → Bool) (l : Loop V) : Form Nat → Loop Bool
  | .atom i => l.map (A i)
  | .not p => (p.table A l).map Bool.not
  | .and p q => (p.table A l).zip Bool.and (q.table A l)
  | .or p q => (p.table A l).zip Bool.or (q.table A l)
  | .implies p q => (p.table A l).zip (fun a b => !a || b) (q.table A l)
  | .always p => (p.table A l).throughout
  | .eventually p => (p.table A l).sometime
  | .leadsTo p q => ((p.table A l).zip (fun a b => !a || b) (q.table A l).sometime).throughout

theorem Loop.zip_alike {α β γ δ} {f : α → β → γ} {a : Loop α} {b : Loop β} {l : Loop δ} (h : a.Alike l)
    (k : b.Alike l) : (a.zip f b).Alike l := by
  simp [Loop.Alike, Loop.zip, h.1, h.2, k.1, k.2]

theorem Form.table_alike {A l} : ∀ {f : Form Nat}, (f.table A l).Alike l
  | .atom _ => Loop.map_alike ⟨rfl, rfl⟩
  | .not _ => Loop.map_alike table_alike
  | .and _ _ | .or _ _ | .implies _ _ => Loop.zip_alike table_alike table_alike
  | .always _ => Loop.throughout_alike table_alike
  | .eventually _ => Loop.sometime_alike table_alike
  | .leadsTo _ _ => Loop.throughout_alike (Loop.zip_alike table_alike (Loop.sometime_alike table_alike))

theorem Loop.alike_both {α β γ} {a : Loop α} {b : Loop β} {l : Loop γ} (h : a.Alike l) (k : b.Alike l) :
    a.Alike b := ⟨h.1.trans k.1.symm, h.2.trans k.2.symm⟩

theorem Form.table_sat {A l} {P : Nat → V → Prop} (same : ∀ i v, A i v = true ↔ P i v) : ∀ {f : Form Nat} {n},
    (f.table A l).run n = true ↔ f.Sat P l.run n
  | .atom i, n => by rw [Form.table, Loop.run_map]; exact same i _
  | .not p, n => by
    rw [Form.table, Loop.run_map, Form.Sat, ← table_sat same (f := p), Bool.not_eq_true', Bool.not_eq_true]
  | .and p q, n => by
    rw [Form.table, Loop.run_zip (Loop.alike_both table_alike table_alike), Bool.and_eq_true,
      table_sat same (f := p), table_sat same (f := q), Form.Sat]
  | .or p q, n => by
    rw [Form.table, Loop.run_zip (Loop.alike_both table_alike table_alike), Bool.or_eq_true,
      table_sat same (f := p), table_sat same (f := q), Form.Sat]
  | .implies p q, n => by
    rw [Form.table, Loop.run_zip (Loop.alike_both table_alike table_alike), Form.Sat,
      ← table_sat same (f := p), ← table_sat same (f := q)]
    cases (p.table A l).run n <;> simp
  | .always p, n => by
    rw [Form.table, Loop.run_throughout, Form.Sat]
    exact forall_congr' fun m => imp_congr_right fun _ => table_sat same (f := p)
  | .eventually p, n => by
    rw [Form.table, Loop.run_sometime, Form.Sat]
    exact exists_congr fun m => and_congr_right fun _ => table_sat same (f := p)
  | .leadsTo p q, n => by
    rw [Form.table, Loop.run_throughout, Form.Sat]
    refine forall_congr' fun m => imp_congr_right fun _ => ?_
    rw [Loop.run_zip (Loop.alike_both table_alike (Loop.sometime_alike table_alike)), ← table_sat same (f := p)]
    have later : (q.table A l).sometime.run m = true ↔ ∃ k, m ≤ k ∧ q.Sat P l.run k := by
      rw [Loop.run_sometime]
      exact exists_congr fun k => and_congr_right fun _ => table_sat same (f := q)
    rw [← later]
    cases (p.table A l).run m <;> simp

/-! ## What a state says -/

/-- Is the atom true? A fault and a gap are no truth, and `answered` refuses them. -/
def JudgedT.reads (j : JudgedT) (i : Nat) (v : V) : Bool :=
  match j.truth i v with | .ok b => b | _ => false

theorem JudgedT.reads_iff {j : JudgedT} {i v} : j.reads i v = true ↔ j.truth i v = .ok true := by
  unfold JudgedT.reads
  split
  · rename_i b e
    rw [e]
    simp
  · rename_i no
    simp only [Bool.false_eq_true, false_iff]
    exact no true

def isOk {α} : Res α → Bool
  | .ok _ => true
  | _ => false

theorem isOk_iff {α} {r : Res α} : isOk r = true ↔ ∃ a, r = .ok a := by
  cases r <;> simp [isOk]

/-- Every atom and every action of the fairness has a meaning at `v`. -/
def TemporalContext.answered (c : TemporalContext) (j : JudgedT) (v : V) : Bool :=
  (j.form.atoms.all fun i => isOk (j.truth i v)) && c.fairness.clauses.all fun k => isOk (c.fairness.changes k v)

theorem TemporalContext.answered_iff {c : TemporalContext} {j v} : c.answered j v = true ↔ c.Answers j v := by
  simp only [TemporalContext.answered, Bool.and_eq_true, List.all_eq_true, isOk_iff]
  exact ⟨fun h => ⟨h.1, h.2⟩, fun h => ⟨h.1, h.2⟩⟩

/-- The action has a meaning and changes nothing. -/
def Fairness.idle (f : Fairness) (k : Clause) (v : V) : Bool :=
  match f.changes k v with | .ok [] => true | _ => false

def Fairness.took (f : Fairness) (k : Clause) (v w : V) : Bool :=
  match f.changes k v with | .ok ws => mem w ws | _ => false

theorem Fairness.idle_iff {f : Fairness} {k v} : f.idle k v = true ↔ f.Disabled k v := by
  unfold Fairness.idle Fairness.Disabled
  split <;> simp_all

theorem Fairness.took_iff {f : Fairness} {k v w} : f.took k v w = true ↔ f.Takes k v w := by
  unfold Fairness.took Fairness.Takes
  split
  · rename_i ws e
    simp [e, mem_iff]
  · rename_i no
    simp only [Bool.false_eq_true, false_iff, not_exists, not_and]
    exact fun ws e => absurd e (no ws)

def Program.goes (p : Program) (v w : V) : Bool := w.same v || mem w (legal.steps p v)

theorem mem_steps_iff {p : Program} {v w : V} : w ∈ legal.steps p v ↔ w ∈ p.edges v := by
  unfold legal.steps Program.edges
  split
  · rename_i ws f e
    simp only [e, mem_dedup]
  · rename_i no
    split
    · rename_i ws f e
      exact absurd e (no ws f)
    · rfl

theorem Program.goes_iff {p : Program} {v w} : p.goes v w = true ↔ p.Moves v w := by
  simp only [Program.goes, Bool.or_eq_true, same_iff, mem_iff, mem_steps_iff, Program.Moves]

/-! ## A lasso that breaks a property -/

/-- Does the loop keep the clause? Weak: the action is disabled somewhere on it. Strong: everywhere. Or it is
taken somewhere, also on the step that closes the loop. -/
def Fairness.kept (f : Fairness) (l : Loop V) (k : Clause) : Bool :=
  (match k.strong with
    | false => l.cycle.any (f.idle k)
    | true => l.cycle.all (f.idle k)) ||
  l.steps.cycle.any fun e => f.took k e.1 e.2

theorem Fairness.kept_sound {f : Fairness} {l k} (h : f.kept l k = true) : f.Keeps l.run k := by
  unfold Fairness.kept at h
  unfold Fairness.Keeps
  rcases Bool.or_eq_true _ _ |>.mp h with h | h
  · left
    cases s : k.strong <;> simp only [s] at h
    · obtain ⟨x, hx, idle⟩ := List.any_eq_true.mp h
      intro n
      obtain ⟨m, le, e⟩ := l.run_often hx n
      exact ⟨m, le, Fairness.idle_iff.mp (e ▸ idle)⟩
    · exact ⟨l.stem.length, fun m le => Fairness.idle_iff.mp (List.all_eq_true.mp h _ (l.run_late le))⟩
  · right
    obtain ⟨x, hx, took⟩ := List.any_eq_true.mp h
    intro n
    obtain ⟨m, le, e⟩ := l.steps.run_often hx n
    rw [Loop.run_steps] at e
    subst e
    exact ⟨m, le, Fairness.took_iff.mp took⟩

/-- Every step of the lasso is one of the model, and its loop is fair. -/
def TemporalContext.fairly (c : TemporalContext) (l : Loop V) : Bool :=
  (l.steps.states.all fun e => c.base.goes e.1 e.2) && c.fairness.clauses.all (c.fairness.kept l)

theorem TemporalContext.fairly_sound {c : TemporalContext} {l} (h : c.fairly l = true) :
    c.base.Runs l.run ∧ c.fairness.Fair l.run := by
  simp only [TemporalContext.fairly, Bool.and_eq_true, List.all_eq_true] at h
  refine ⟨fun n => ?_, fun k hk => Fairness.kept_sound (h.2 k hk)⟩
  have := h.1 _ (l.steps.run_mem n)
  rw [Loop.run_steps] at this
  exact Program.goes_iff.mp this

/-- The step breaks no step property and no refinement. -/
def TemporalContext.still (c : TemporalContext) (v w : V) : Bool :=
  c.refined.steps.keeps v w && match c.refined.moves ⟨v, w⟩ with | .ok none => true | _ => false

/-- Is the lasso a fair behavior of the model that breaks the property, and nothing else? -/
def TemporalContext.refutes (c : TemporalContext) (j : JudgedT) (l : Loop V) : Bool :=
  mem (l.run 0) c.base.starts && l.states.all (legal.good' c.base) &&
    (match c.refined.opens (l.run 0) with | .ok none => true | _ => false) &&
    (l.steps.states.all fun e => c.still e.1 e.2) && l.states.all (c.answered j) && c.fairly l &&
    !(j.form.table j.reads l).run 0

theorem TemporalContext.refutes_sound {c : TemporalContext} {j l} (h : c.refutes j l = true) :
    c.Refutes j l.run := by
  simp only [TemporalContext.refutes, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨start, clean⟩, opens⟩, quiet⟩, answers⟩, fair⟩, fails⟩ := h
  obtain ⟨runs, fair⟩ := TemporalContext.fairly_sound fair
  have quiet : ∀ n, c.still (l.run n) (l.run (n + 1)) = true := fun n => by
    have := quiet _ (l.steps.run_mem n)
    rwa [Loop.run_steps] at this
  refine ⟨⟨mem_iff.mp start, runs⟩, fun n => good_diagnostic (clean _ (l.run_mem n)), ?_, fun n => ?_, fun n => ?_,
    fun n => TemporalContext.answered_iff.mp (answers _ (l.run_mem n)), fair, fun sat => ?_⟩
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
  · have := (Form.table_sat (fun i v => JudgedT.reads_iff)).mpr sat
    rw [this] at fails
    cases fails

/-- The judged property at a place. -/
def TemporalContext.at_ (c : TemporalContext) (k : Occurrence) : Option JudgedT :=
  c.judged.find? fun j => decide (j.at_ = k)

theorem TemporalContext.at_some {c : TemporalContext} {k j} (h : c.at_ k = some j) : j ∈ c.judged ∧ j.at_ = k :=
  ⟨List.mem_of_find?_eq_some h, by simpa using List.find?_some h⟩

def brokenT (c : TemporalContext) (k : Occurrence) (l : Loop V) : Bool :=
  match c.at_ k with | some j => c.refutes j l | none => false

theorem violationT {g m scope c k l} (bound : BoundT g m scope c) (h : brokenT c k l = true) :
    ViolationT g m scope k l := by
  unfold brokenT at h
  split at h
  · rename_i j e
    obtain ⟨mem, place⟩ := TemporalContext.at_some e
    exact ⟨c, bound, j, mem, place, TemporalContext.refutes_sound h⟩
  · cases h

/-! ## The reachable states, exactly -/

theorem reached_mem {p : Program} {all : Tree} (starts : p.starts.all all.has = true) (body : Clean p all all) :
    ∀ v, Reached p v → all.Mem v := by
  intro v h
  induction h with
  | start h => exact Tree.mem_of_has (List.all_eq_true.mp starts _ h)
  | step _ e ih =>
    have g := body.at ih
    unfold good at g
    split at g
    · rename_i ws l
      simp only [Program.edges, l, mem_dedup] at e
      exact Tree.mem_of_has (List.all_eq_true.mp g _ e)
    · cases g

/-- Each state is a start, or a step takes to it from one later in the list. -/
def witnessed (p : Program) : List (V × Option V) → Bool
  | [] => true
  | (v, none) :: rest => mem v p.starts && witnessed p rest
  | (w, some v) :: rest => (rest.any fun x => x.1.same v) && mem w (legal.steps p v) && witnessed p rest

theorem witnessed_sound {p : Program} : ∀ {xs}, witnessed p xs = true → ∀ x ∈ xs, Reached p x.1
  | [], _, _, h => by cases h
  | (v, none) :: rest, h, x, hx => by
    simp only [witnessed, Bool.and_eq_true] at h
    rcases List.mem_cons.mp hx with rfl | hx
    · exact .start (mem_iff.mp h.1)
    · exact witnessed_sound h.2 x hx
  | (w, some v) :: rest, h, x, hx => by
    simp only [witnessed, Bool.and_eq_true, List.any_eq_true] at h
    rcases List.mem_cons.mp hx with rfl | hx
    · obtain ⟨y, hy, e⟩ := h.1.1
      exact .step (same_iff.mp e ▸ witnessed_sound h.2 y hy) (mem_steps h.1.2)
    · exact witnessed_sound h.2 x hx

/-- **The set is the reachable states, no more and no fewer.** -/
theorem exactly {p : Program} {all : Tree} {xs} (starts : p.starts.all all.has = true) (body : Clean p all all)
    (paths : witnessed p xs = true) (whole : (all.every fun v => xs.any fun x => x.1.same v) = true) :
    ∀ v, Reached p v ↔ all.Mem v := by
  refine fun v => ⟨reached_mem starts body v, fun h => ?_⟩
  obtain ⟨x, hx, e⟩ := List.any_eq_true.mp (Tree.every_mem whole h)
  exact same_iff.mp e ▸ witnessed_sound paths x hx

/-! ## Trees with a value at each state -/

inductive Map (α : Type) where
  | leaf
  | node (l : Map α) (v : V) (a : α) (r : Map α)
  deriving Inhabited

def Map.find {α} (v : V) : Map α → Option α
  | .leaf => none
  | .node l w a r => match V.cmp v w with | .lt => l.find v | .eq => some a | .gt => r.find v

def Map.toList {α} : Map α → List (V × α)
  | .leaf => []
  | .node l v a r => l.toList ++ (v, a) :: r.toList

theorem Map.mem_of_find {α} {v : V} {a : α} : ∀ {t : Map α}, t.find v = some a → (v, a) ∈ t.toList
  | .node l w b r, h => by
    unfold Map.find at h
    rw [Map.toList]
    split at h
    · exact List.mem_append_left _ (mem_of_find h)
    · rename_i e
      cases h
      cases cmp_eq.mp e
      exact List.mem_append_right _ List.mem_cons_self
    · exact List.mem_append_right _ (List.mem_cons_of_mem _ (mem_of_find h))

/-! ## A fair behavior from every state -/

/-- How a fair behavior goes on from a state: it is the head of a fair loop, or it steps to a state from which
fewer steps are left. -/
inductive Way where
  | loop (l : Loop V)
  | step (left : Nat) (to : V)

def Way.left : Way → Nat
  | .loop _ => 0
  | .step n _ => n

def leads (c : TemporalContext) (ways : Map Way) (v : V) (y : Way)
    (steps : List V := legal.steps c.base v) : Bool :=
  match y with
  | .loop l => l.stem.isEmpty && l.head.same v && c.fairly l
  | .step n w => mem w steps &&
    match ways.find w with | some x => Nat.blt x.left n | none => false

/-- Every state of the set has a way, and every way leads to a fair loop. -/
def closes (c : TemporalContext) (all : Tree) (ways : Map Way) : Bool :=
  (all.every fun v => (ways.find v).isSome) && ways.toList.all fun x => leads c ways x.1 x.2

theorem TemporalContext.Continues.before {c : TemporalContext} {v w} (h : c.Continues w)
    (e : c.base.Moves v w) : c.Continues v := by
  obtain ⟨σ, rfl, runs, fair⟩ := h
  refine ⟨fun | 0 => v | n + 1 => σ n, rfl, fun | 0 => e | n + 1 => runs n, ?_⟩
  exact (Fairness.fair_shift (n := 1) fun i => by rw [Nat.add_comm]).mpr fair

theorem ways_sound {c : TemporalContext} {ways} (h : ∀ x ∈ ways.toList, leads c ways x.1 x.2 = true) :
    ∀ n v x, ways.find v = some x → x.left ≤ n → c.Continues v := by
  intro n
  induction n with
  | zero =>
    intro v x found le
    have k := h _ (Map.mem_of_find found)
    cases x with
    | loop l =>
      simp only [leads, Bool.and_eq_true] at k
      obtain ⟨⟨none, head⟩, fair⟩ := k
      obtain ⟨runs, fair⟩ := TemporalContext.fairly_sound fair
      refine ⟨l.run, ?_, runs, fair⟩
      rw [Loop.run, List.isEmpty_iff.mp none, ← same_iff.mp head]
      simp [Loop.after]
    | step m w =>
      simp only [leads, Bool.and_eq_true] at k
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
      simp only [leads, Bool.and_eq_true] at k
      obtain ⟨go, k⟩ := k
      split at k
      · rename_i y next
        have := Nat.blt_eq.mp k
        simp only [Way.left] at le
        exact (ih w y next (by omega)).before (.inr (mem_steps go))
      · cases k

theorem closes_sound {c : TemporalContext} {all ways} (h : closes c all ways = true) :
    ∀ v, all.Mem v → c.Continues v := by
  simp only [closes, Bool.and_eq_true, List.all_eq_true] at h
  intro v m
  obtain ⟨x, found⟩ := Option.isSome_iff_exists.mp (Tree.every_mem h.1 m)
  exact ways_sound (fun x hx => h.2 x hx) _ v x found (Nat.le_refl _)

/-! ## Graphs without a fair run -/

/-- An edge of a graph, with the marks that it bears. -/
structure Arc where
  src : Nat
  dst : Nat
  marks : List Nat
  deriving DecidableEq

def Arc.has (a : Arc) (c : Nat) : Bool := a.marks.any (Nat.beq c)

/-- What a run must do. -/
inductive Cond where
  /-- Bear the mark again and again. -/
  | often (c : Nat)
  /-- Bear the first mark from some point on, or the second again and again. -/
  | strong (idle took : Nat)
  deriving DecidableEq

def Cond.Met (e : Nat → Arc) : Cond → Prop
  | .often c => ∀ n, ∃ m, n ≤ m ∧ (e m).has c = true
  | .strong i t => (∃ n, ∀ m, n ≤ m → (e m).has i = true) ∨ ∀ n, ∃ m, n ≤ m ∧ (e m).has t = true

/-- Why no run that meets the conditions stays within some edges forever. -/
inductive Empty where
  /-- There are none. -/
  | done
  /-- None bears a mark that must come again and again. -/
  | often (c : Nat)
  /-- None bears the second mark of a strong condition. So from some point on all bear the first, and no run
  stays within the edges that do. The whole component is not given up. -/
  | strong (idle took : Nat) (rest : Empty)
  /-- No edge leaves the nodes below `cut`. So a run stays below from some point on, or never goes there. -/
  | split (cut : Nat) (low high : Empty)
  deriving Inhabited

def Empty.check (cs : List Cond) : Empty → List Arc → Bool
  | .done, es => es.isEmpty
  | .often c, es => decide (.often c ∈ cs) && es.all (!·.has c)
  | .strong i t rest, es => decide (.strong i t ∈ cs) && es.all (!·.has t) && rest.check cs (es.filter (·.has i))
  | .split n low high, es => (es.all fun a => !Nat.blt a.src n || Nat.blt a.dst n) &&
      low.check cs (es.filter fun a => Nat.blt a.src n) && high.check cs (es.filter fun a => !Nat.blt a.dst n)

theorem Empty.sound {cs} {e : Nat → Arc} (joined : ∀ n, (e n).dst = (e (n + 1)).src)
    (met : ∀ c ∈ cs, c.Met e) : ∀ {p : Empty} {es}, p.check cs es = true → ∀ n, ¬ ∀ m, n ≤ m → e m ∈ es
  | .done, es, h, n, stays => by
    have := stays n (Nat.le_refl _)
    rw [List.isEmpty_iff.mp h] at this
    cases this
  | .often c, es, h, n, stays => by
    simp only [Empty.check, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
    obtain ⟨m, le, yes⟩ := met _ h.1 n
    have := h.2 _ (stays m le)
    simp [yes] at this
  | .strong i t rest, es, h, n, stays => by
    simp only [Empty.check, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
    rcases met _ h.1.1 with ⟨k, idle⟩ | took
    · refine Empty.sound joined met h.2 (max n k) fun m le => List.mem_filter.mpr ⟨stays m ?_, idle m ?_⟩ <;> omega
    · obtain ⟨m, le, yes⟩ := took n
      have := h.1.2 _ (stays m le)
      simp [yes] at this
  | .split cut low high, es, h, n, stays => by
    simp only [Empty.check, Bool.and_eq_true, List.all_eq_true] at h
    by_cases down : ∃ k, n ≤ k ∧ Nat.blt (e k).src cut = true
    · obtain ⟨k, le, below⟩ := down
      have all : ∀ i, Nat.blt (e (k + i)).src cut = true := by
        intro i
        induction i with
        | zero => exact below
        | succ i ih =>
          have := h.1.1 _ (stays (k + i) (by omega))
          rw [ih, Bool.not_true, Bool.false_or, joined] at this
          exact this
      refine Empty.sound joined met h.1.2 k fun m le' => List.mem_filter.mpr ⟨stays m (by omega), ?_⟩
      obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le le'
      exact all i
    · refine Empty.sound joined met h.2 n fun m le => List.mem_filter.mpr ⟨stays m le, ?_⟩
      rw [joined]
      simp only [Bool.not_eq_true']
      exact Bool.not_eq_true _ |>.mp fun yes => down ⟨m + 1, by omega, yes⟩

/-! ## The product of the states with a formula -/

/-- A formula with one temporal operator, to which the others come down. -/
inductive Plain where
  | atom (i : Nat)
  | not (p : Plain)
  | and (p q : Plain)
  | always (p : Plain)
  deriving DecidableEq

def Plain.Sat (P : Nat → V → Prop) (σ : Nat → V) : Plain → Nat → Prop
  | .atom i, n => P i (σ n)
  | .not p, n => ¬ p.Sat P σ n
  | .and p q, n => p.Sat P σ n ∧ q.Sat P σ n
  | .always p, n => ∀ m, n ≤ m → p.Sat P σ m

def Plain.imp (p q : Plain) : Plain := .not (.and p (.not q))
def Plain.ev (p : Plain) : Plain := .not (.always (.not p))

def Form.plain : Form Nat → Plain
  | .atom i => .atom i
  | .not p => .not p.plain
  | .and p q => .and p.plain q.plain
  | .or p q => .not (.and (.not p.plain) (.not q.plain))
  | .implies p q => p.plain.imp q.plain
  | .always p => .always p.plain
  | .eventually p => p.plain.ev
  | .leadsTo p q => .always (p.plain.imp q.plain.ev)

theorem Plain.sat_imp {P σ n} {p q : Plain} : (p.imp q).Sat P σ n ↔ (p.Sat P σ n → q.Sat P σ n) := by
  simp only [Plain.imp, Plain.Sat, not_and, Classical.not_not]

theorem Plain.sat_ev {P σ n} {p : Plain} : p.ev.Sat P σ n ↔ ∃ m, n ≤ m ∧ p.Sat P σ m := by
  simp only [Plain.ev, Plain.Sat, Classical.not_forall, Classical.not_not, exists_prop]

theorem Form.plain_sat {P σ} : ∀ {f : Form Nat} {n}, f.plain.Sat P σ n ↔ f.Sat P σ n
  | .atom _, _ => .rfl
  | .not p, _ => not_congr (plain_sat (f := p))
  | .and p q, _ => and_congr (plain_sat (f := p)) (plain_sat (f := q))
  | .or p q, n => by
    simp only [Form.plain, Plain.Sat, Form.Sat, plain_sat (f := p), plain_sat (f := q)]
    exact ⟨fun h => Classical.byContradiction fun no => h ⟨fun a => no (.inl a), fun b => no (.inr b)⟩,
      fun h k => h.elim k.1 k.2⟩
  | .implies p q, _ => Plain.sat_imp.trans (imp_congr (plain_sat (f := p)) (plain_sat (f := q)))
  | .always p, _ => forall_congr' fun _ => imp_congr_right fun _ => plain_sat (f := p)
  | .eventually p, _ => Plain.sat_ev.trans (exists_congr fun _ => and_congr_right fun _ => plain_sat (f := p))
  | .leadsTo p q, _ => forall_congr' fun _ => imp_congr_right fun _ => Plain.sat_imp.trans
      (imp_congr (plain_sat (f := p))
        (Plain.sat_ev.trans (exists_congr fun _ => and_congr_right fun _ => plain_sat (f := q))))

/-- The bodies of the `always` in a formula. A node of the product guesses for each whether it holds from now
on. -/
def Plain.bodies : Plain → List Plain
  | .atom _ => []
  | .not p => p.bodies
  | .and p q => p.bodies ++ q.bodies
  | .always p => p :: p.bodies

theorem Plain.bodies_closed : ∀ {f p : Plain}, p ∈ f.bodies → ∀ q ∈ p.bodies, q ∈ f.bodies
  | .not f, _, h, q, hq => bodies_closed (f := f) h q hq
  | .and f g, _, h, q, hq => by
    rcases List.mem_append.mp h with h | h
    · exact List.mem_append_left _ (bodies_closed h q hq)
    · exact List.mem_append_right _ (bodies_closed h q hq)
  | .always f, _, h, q, hq => by
    rcases List.mem_cons.mp h with rfl | h
    · exact List.mem_cons_of_mem _ hq
    · exact List.mem_cons_of_mem _ (bodies_closed h q hq)

/-- The guess for `p`. -/
def guess (p : Plain) : List Plain → List Bool → Bool
  | q :: qs, b :: bs => if q = p then b else guess p qs bs
  | _, _ => false

/-- The truth value of a formula, from those of its atoms and the guesses. -/
def Plain.value (A : Nat → Bool) (ps : List Plain) (bs : List Bool) : Plain → Bool
  | .atom i => A i
  | .not p => !p.value A ps bs
  | .and p q => p.value A ps bs && q.value A ps bs
  | .always p => guess p ps bs

/-- A guess that a body always holds needs it to hold now. -/
def viable (A : Nat → Bool) (ps : List Plain) (bs : List Bool) : Bool :=
  ps.all fun p => !guess p ps bs || p.value A ps bs

/-- A body always holds now if it holds now and always holds next. -/
def carries (A : Nat → Bool) (ps : List Plain) (bs bs' : List Bool) : Bool :=
  ps.all fun p => guess p ps bs == (p.value A ps bs && guess p ps bs')

/-- Every list of `n` truth values. -/
def vectors : Nat → List (List Bool)
  | 0 => [[]]
  | n + 1 => (vectors n).flatMap fun bs => [false :: bs, true :: bs]

theorem mem_vectors : ∀ {bs : List Bool}, bs ∈ vectors bs.length
  | [] => List.mem_singleton.mpr rfl
  | b :: bs => List.mem_flatMap.mpr ⟨bs, mem_vectors, by cases b <;> simp⟩

section Truth
open Classical

/-- The guesses that a behavior makes true. -/
noncomputable def truths (P : Nat → V → Prop) (σ : Nat → V) (ps : List Plain) (n : Nat) : List Bool :=
  ps.map fun p => decide ((Plain.always p).Sat P σ n)

theorem guess_truths {P σ n} {p : Plain} : ∀ {ps}, p ∈ ps →
    guess p ps (truths P σ ps n) = decide ((Plain.always p).Sat P σ n)
  | q :: qs, h => by
    simp only [truths, List.map_cons, guess]
    split
    · rename_i e
      rw [e]
    · rename_i no
      rcases List.mem_cons.mp h with rfl | h
      · exact absurd rfl no
      · exact guess_truths h

theorem value_truths {P σ n ps} {A : Nat → V → Bool} (same : ∀ i v, A i v = true ↔ P i v) : ∀ {f : Plain},
    (∀ p ∈ f.bodies, p ∈ ps) → f.value (A · (σ n)) ps (truths P σ ps n) = decide (f.Sat P σ n)
  | .atom i, _ => by
    rw [Plain.value, Bool.eq_iff_iff, same, decide_eq_true_eq]
    rfl
  | .not p, h => by
    rw [Plain.value, value_truths same (f := p) h, Bool.eq_iff_iff]
    simp only [Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq]
    rfl
  | .and p q, h => by
    rw [Plain.value, value_truths same (f := p) fun x hx => h x (List.mem_append_left _ hx),
      value_truths same (f := q) fun x hx => h x (List.mem_append_right _ hx), Bool.eq_iff_iff]
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    rfl
  | .always p, h => guess_truths (h p List.mem_cons_self)

theorem viable_truths {P σ n ps} {A : Nat → V → Bool} (same : ∀ i v, A i v = true ↔ P i v)
    (closed : ∀ p ∈ ps, ∀ q ∈ p.bodies, q ∈ ps) : viable (A · (σ n)) ps (truths P σ ps n) = true := by
  refine List.all_eq_true.mpr fun p hp => ?_
  rw [guess_truths hp, value_truths same (closed p hp)]
  by_cases h : (Plain.always p).Sat P σ n
  · simp [h n (Nat.le_refl _)]
  · simp [h]

theorem carries_truths {P σ n ps} {A : Nat → V → Bool} (same : ∀ i v, A i v = true ↔ P i v)
    (closed : ∀ p ∈ ps, ∀ q ∈ p.bodies, q ∈ ps) :
    carries (A · (σ n)) ps (truths P σ ps n) (truths P σ ps (n + 1)) = true := by
  refine List.all_eq_true.mpr fun p hp => ?_
  rw [guess_truths hp, guess_truths hp, value_truths same (closed p hp), beq_iff_eq, Bool.eq_iff_iff]
  simp only [decide_eq_true_eq, Bool.and_eq_true]
  constructor
  · exact fun h => ⟨h n (Nat.le_refl _), fun m le => h m (by omega)⟩
  · rintro ⟨now, later⟩ m le
    rcases Nat.eq_or_lt_of_le le with rfl | lt
    · exact now
    · exact later m lt

/-! ### Marks and conditions -/

/-- The marks of a step for the fairness: two for each clause, from `n` on. -/
def fairMarks (f : Fairness) (v w : V) : Nat → List Clause → List Nat
  | _, [] => []
  | n, k :: ks => (match k.strong with
      | false => if f.idle k v || f.took k v w then [n] else []
      | true => (if f.idle k v then [n] else []) ++ if f.took k v w then [n + 1] else []) ++
    fairMarks f v w (n + 2) ks

def fairConds : Nat → List Clause → List Cond
  | _, [] => []
  | n, k :: ks => (match k.strong with | false => .often n | true => .strong n (n + 1)) :: fairConds (n + 2) ks

/-- The marks of a node for the formula: a body always holds, or it does not hold now. So a guess that it does
not always hold must come true. -/
def bodyMarks (A : Nat → Bool) (ps : List Plain) (bs : List Bool) : Nat → List Plain → List Nat
  | _, [] => []
  | n, p :: rest => (if guess p ps bs || !p.value A ps bs then [n] else []) ++ bodyMarks A ps bs (n + 1) rest

def bodyConds : Nat → List Plain → List Cond
  | _, [] => []
  | n, _ :: rest => .often n :: bodyConds (n + 1) rest

theorem Arc.has_of {a : Arc} {c} (h : c ∈ a.marks) : a.has c = true :=
  List.any_eq_true.mpr ⟨c, h, Nat.beq_refl c⟩

theorem fair_met {f : Fairness} {σ : Nat → V} {e : Nat → Arc} : ∀ {ks n}, (∀ k ∈ ks, f.Keeps σ k) →
    (∀ m, ∀ c ∈ fairMarks f (σ m) (σ (m + 1)) n ks, c ∈ (e m).marks) → ∀ c ∈ fairConds n ks, c.Met e
  | [], _, _, _, _, h => by cases h
  | k :: ks, n, keeps, marks, c, hc => by
    rcases List.mem_cons.mp hc with rfl | hc
    · have one := keeps k List.mem_cons_self
      have mark : ∀ m, ∀ c ∈ (match k.strong with
          | false => if f.idle k (σ m) || f.took k (σ m) (σ (m + 1)) then [n] else []
          | true => (if f.idle k (σ m) then [n] else []) ++
              if f.took k (σ m) (σ (m + 1)) then [n + 1] else [] : List Nat), c ∈ (e m).marks :=
        fun m c h => marks m c (List.mem_append_left _ h)
      unfold Fairness.Keeps at one
      cases s : k.strong <;> simp only [s] at one mark ⊢
      · intro a
        rcases one with idle | took
        · obtain ⟨m, le, d⟩ := idle a
          exact ⟨m, le, Arc.has_of (mark m n (by simp [Fairness.idle_iff.mpr d]))⟩
        · obtain ⟨m, le, d⟩ := took a
          exact ⟨m, le, Arc.has_of (mark m n (by simp [Fairness.took_iff.mpr d]))⟩
      · rcases one with ⟨a, idle⟩ | took
        · exact .inl ⟨a, fun m le => Arc.has_of (mark m n (by simp [Fairness.idle_iff.mpr (idle m le)]))⟩
        · refine .inr fun a => ?_
          obtain ⟨m, le, d⟩ := took a
          exact ⟨m, le, Arc.has_of (mark m (n + 1) (by simp [Fairness.took_iff.mpr d]))⟩
    · exact fair_met (fun j hj => keeps j (List.mem_cons_of_mem _ hj))
        (fun m c h => marks m c (List.mem_append_right _ h)) c hc

theorem body_met {P σ ps} {A : Nat → V → Bool} {e : Nat → Arc} (same : ∀ i v, A i v = true ↔ P i v)
    (closed : ∀ p ∈ ps, ∀ q ∈ p.bodies, q ∈ ps) : ∀ {rest n}, (∀ p ∈ rest, p ∈ ps) →
    (∀ m, ∀ c ∈ bodyMarks (A · (σ m)) ps (truths P σ ps m) n rest, c ∈ (e m).marks) →
    ∀ c ∈ bodyConds n rest, c.Met e
  | [], _, _, _, _, h => by cases h
  | p :: rest, n, sub, marks, c, hc => by
    rcases List.mem_cons.mp hc with rfl | hc
    · intro a
      have hp := sub p List.mem_cons_self
      have mark : ∀ m, ((Plain.always p).Sat P σ m ∨ ¬ p.Sat P σ m) → (e m).has n = true := by
        intro m h
        refine Arc.has_of (marks m n (List.mem_append_left _ ?_))
        rw [guess_truths hp, value_truths same (closed p hp)]
        rcases h with h | h <;> simp [h]
      by_cases h : (Plain.always p).Sat P σ a
      · exact ⟨a, Nat.le_refl _, mark a (.inl h)⟩
      · simp only [Plain.Sat, Classical.not_forall] at h
        obtain ⟨m, le, no⟩ := h
        exact ⟨m, le, mark m (.inr no)⟩
    · exact body_met same closed (fun q hq => sub q (List.mem_cons_of_mem _ hq))
        (fun m c h => marks m c (List.mem_append_right _ h)) c hc

end Truth

/-! ### The graph -/

/-- The nodes of the product: at each state the guesses that a run may make there, each with its number. -/
abbrev Nodes := Map (List (List Bool × Nat))

def numberOf (bs : List Bool) : List (List Bool × Nat) → Option Nat
  | [] => none
  | (cs, i) :: rest => if cs = bs then some i else numberOf bs rest

def Nodes.number (ns : Nodes) (v : V) (bs : List Bool) : Option Nat := (ns.find v).bind (numberOf bs)

theorem numberOf_mem {bs i} : ∀ {xs}, numberOf bs xs = some i → (bs, i) ∈ xs
  | (cs, k) :: rest, h => by
    unfold numberOf at h
    split at h
    · rename_i e
      cases h
      exact e ▸ List.mem_cons_self
    · exact List.mem_cons_of_mem _ (numberOf_mem h)

/-- All the lists, or none if one is missing. -/
def joined {α} : List (Option (List α)) → Option (List α)
  | [] => some []
  | none :: _ => none
  | some xs :: rest => match joined rest with
    | none => none
    | some ys => some (xs ++ ys)

theorem joined_mem {α} {x} : ∀ {rows : List (Option (List α))} {all}, joined rows = some all → x ∈ rows →
    ∃ ys, x = some ys ∧ ∀ y ∈ ys, y ∈ all
  | some xs :: rest, all, h, hx => by
    unfold joined at h
    split at h <;> try contradiction
    rename_i ys e
    cases h
    rcases List.mem_cons.mp hx with rfl | hx
    · exact ⟨xs, rfl, fun y hy => List.mem_append_left _ hy⟩
    · obtain ⟨zs, z, sub⟩ := joined_mem e hx
      exact ⟨zs, z, fun y hy => List.mem_append_right _ (sub y hy)⟩

/-- The product for the fairness of `c`, atoms with values `A`, and formulas `ps`. -/
structure Product where
  context : TemporalContext
  values : Nat → V → Bool
  bodies : List Plain

def Product.marksFor (x : Product) (f : Fairness) (v : V) (bs : List Bool) (w : V) : List Nat :=
  let ks := f.clauses
  fairMarks f v w 0 ks ++ bodyMarks (x.values · v) x.bodies bs (2 * ks.length) x.bodies

def Product.marks (x : Product) (v : V) (bs : List Bool) (w : V) : List Nat :=
  x.marksFor x.context.fairness v bs w

def Product.conds (x : Product) : List Cond :=
  let ks := x.context.fairness.clauses
  fairConds 0 ks ++ bodyConds (2 * ks.length) x.bodies

/-- The arcs from one node to each state that may come next, with every guess that may be right there. A node
that is missing gives nothing. -/
def Product.arcsTo (x : Product) (ns : Nodes) (v : V) (bs : List Bool) (i : Nat) (w : V) : Option (List Arc) :=
  let marks := x.marks v bs w
  joined (((vectors x.bodies.length).filter fun cs =>
      carries (x.values · v) x.bodies bs cs && viable (x.values · w) x.bodies cs).map fun cs =>
    (ns.number w cs).map fun k => [⟨i, k, marks⟩])

def Product.arcs (x : Product) (ns : Nodes) : Option (List Arc) :=
  joined (ns.toList.flatMap fun (v, rows) => rows.flatMap fun (bs, i) =>
    (v :: legal.steps x.context.base v).map (x.arcsTo ns v bs i))

/-- **No fair run goes through the product.** `first` says that the run begins in it. -/
theorem Product.none {x : Product} {ns es p} {P : Nat → V → Prop} {σ : Nat → V}
    (same : ∀ i v, x.values i v = true ↔ P i v) (closed : ∀ p ∈ x.bodies, ∀ q ∈ p.bodies, q ∈ x.bodies)
    (arcs : x.arcs ns = some es) (dead : Empty.check x.conds p es = true)
    (runs : x.context.base.Runs σ) (fair : x.context.fairness.Fair σ)
    (first : (ns.number (σ 0) (truths P σ x.bodies 0)).isSome = true) : False := by
  have step : ∀ n i, ns.number (σ n) (truths P σ x.bodies n) = some i →
      ∃ k, ns.number (σ (n + 1)) (truths P σ x.bodies (n + 1)) = some k ∧
        ⟨i, k, x.marks (σ n) (truths P σ x.bodies n) (σ (n + 1))⟩ ∈ es := by
    intro n i here
    obtain ⟨rows, found, row⟩ := Option.bind_eq_some_iff.mp here
    have next : σ (n + 1) ∈ σ n :: legal.steps x.context.base (σ n) := by
      rcases runs n with stays | goes
      · exact stays ▸ List.mem_cons_self
      · exact List.mem_cons_of_mem _ (mem_steps_iff.mpr goes)
    obtain ⟨ys, one, sub⟩ := joined_mem arcs (List.mem_flatMap.mpr ⟨_, Map.mem_of_find found,
      List.mem_flatMap.mpr ⟨_, numberOf_mem row, List.mem_map.mpr ⟨_, next, rfl⟩⟩⟩)
    have right : truths P σ x.bodies (n + 1) ∈ (vectors x.bodies.length).filter fun cs =>
        carries (x.values · (σ n)) x.bodies (truths P σ x.bodies n) cs &&
          viable (x.values · (σ (n + 1))) x.bodies cs := by
      refine List.mem_filter.mpr ⟨?_, ?_⟩
      · have := @mem_vectors (truths P σ x.bodies (n + 1))
        rwa [show (truths P σ x.bodies (n + 1)).length = x.bodies.length by simp [truths]] at this
      · rw [carries_truths same closed, viable_truths same closed, Bool.and_self]
    obtain ⟨zs, z, sub'⟩ := joined_mem one (List.mem_map.mpr ⟨_, right, rfl⟩)
    cases there : ns.number (σ (n + 1)) (truths P σ x.bodies (n + 1)) with
    | none => rw [there] at z; cases z
    | some k =>
      rw [there] at z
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

/-! ## Every fair behavior satisfies a property -/

/-- The product in which a behavior that breaks the property would run. -/
def TemporalContext.product (c : TemporalContext) (j : JudgedT) : Product := ⟨c, j.reads, j.form.plain.bodies⟩

/-- Every guess by which the property may fail at this state is in the product. -/
def Product.beginsAt (x : Product) (ns : Nodes) (f : Plain) (v : V) : Bool :=
  (vectors x.bodies.length).all fun bs =>
    !(viable (x.values · v) x.bodies bs && !f.value (x.values · v) x.bodies bs) || (ns.number v bs).isSome

/-- Each start is there with every guess by which the property may fail. -/
def Product.begins (x : Product) (ns : Nodes) (f : Plain) : Bool :=
  x.context.base.starts.all (x.beginsAt ns f)

theorem sat_all {c : TemporalContext} {j ns es p} (first : (c.product j).begins ns j.form.plain = true)
    (arcs : (c.product j).arcs ns = some es) (dead : Empty.check (c.product j).conds p es = true) :
    ∀ σ, c.base.Behaves σ → c.fairness.Fair σ → j.Sat σ := by
  classical
  intro σ behaves fair
  refine Decidable.byContradiction fun no => ?_
  have same : ∀ i v, (c.product j).values i v = true ↔ (fun i v => j.truth i v = .ok true) i v :=
    fun i v => JudgedT.reads_iff
  have closed : ∀ p ∈ (c.product j).bodies, ∀ q ∈ p.bodies, q ∈ (c.product j).bodies :=
    fun p hp => Plain.bodies_closed hp
  refine Product.none same closed arcs dead behaves.2 fair ?_
  have all := List.all_eq_true.mp (List.all_eq_true.mp first _ behaves.1) _
    (show truths (fun i v => j.truth i v = .ok true) σ (c.product j).bodies 0 ∈ _ by
      have := @mem_vectors (truths (fun i v => j.truth i v = .ok true) σ (c.product j).bodies 0)
      rwa [show (truths (fun i v => j.truth i v = .ok true) σ (c.product j).bodies 0).length =
        (c.product j).bodies.length by simp [truths]] at this)
  have value := value_truths (n := 0) (σ := σ) same (f := j.form.plain) (ps := (c.product j).bodies) fun _ h => h
  rw [viable_truths same closed, value] at all
  have fails : ¬ j.form.plain.Sat (fun i v => j.truth i v = .ok true) σ 0 := fun s => no (Form.plain_sat.mp s)
  simpa [fails] using all

/-- What a search gives for a property that holds. The arcs are here so that the kernel computes them once. -/
structure Proof where
  ways : Map Way
  nodes : Nodes
  arcs : List Arc
  empty : Empty

/-- **A property holds.** `all` has every reachable state, as for the states themselves. -/
theorem holds_of {c : TemporalContext} {j all} {p : Proof} (reached : ∀ v, Reached c.base v → all.Mem v)
    (answers : all.every (c.answered j) = true) (closed : closes c all p.ways = true)
    (first : (c.product j).begins p.nodes j.form.plain = true)
    (arcs : (c.product j).arcs p.nodes = some p.arcs)
    (dead : Empty.check (c.product j).conds p.empty p.arcs = true) : c.Holds j :=
  ⟨fun v r => TemporalContext.answered_iff.mp (Tree.every_mem answers (reached v r)),
    fun v r => closes_sound closed v (reached v r), sat_all first arcs dead⟩

/-! ## No fair behavior goes on from a state -/

/-- The product of the states alone. -/
def TemporalContext.bare (c : TemporalContext) : Product := ⟨c, fun _ _ => false, []⟩

theorem stuck_of {c : TemporalContext} {v ns es p} (first : (ns.number v []).isSome = true)
    (arcs : c.bare.arcs ns = some es) (dead : Empty.check c.bare.conds p es = true) : ¬ c.Continues v := by
  rintro ⟨σ, rfl, runs, fair⟩
  exact Product.none (x := c.bare) (P := fun _ _ => False) (fun _ _ => by simp [TemporalContext.bare])
    (fun p hp => by simp [TemporalContext.bare] at hp) arcs dead runs fair first

/-! ## Results about the source -/

/-- `readT` by its parts, for a proof that does not evaluate a load. -/
theorem readT_of {g m r f as} (older : readR g m .finite = .ok r) (all : answers g m = .ok (f, as)) :
    readT g m = .ok ⟨r, f, as.map (·.brief), as.filterMap (·.judged)⟩ := by
  simp only [readT, older, all]

theorem holdsAt {c : TemporalContext} {k j} (at_ : c.at_ k = some j) (h : c.Holds j) :
    ∃ j ∈ c.judged, j.at_ = k ∧ c.Holds j :=
  let ⟨mem, place⟩ := TemporalContext.at_some at_
  ⟨j, mem, place, h⟩

/-- Everything that a proof must pass for the property at a place, but for what is about the states alone. -/
def proves (c : TemporalContext) (k : Occurrence) (all : Tree) (p : Proof) : Bool :=
  match c.at_ k with
  | none => false
  | some j => all.every (c.answered j) && closes c all p.ways && (c.product j).begins p.nodes j.form.plain &&
      decide ((c.product j).arcs p.nodes = some p.arcs) && Empty.check (c.product j).conds p.empty p.arcs

theorem proves_sound {c : TemporalContext} {k all p} (reached : ∀ v, Reached c.base v → all.Mem v)
    (h : proves c k all p = true) : ∃ j ∈ c.judged, j.at_ = k ∧ c.Holds j := by
  unfold proves at h
  split at h
  · cases h
  · rename_i j e
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨⟨answers, closed⟩, first⟩, arcs⟩, dead⟩ := h
    exact holdsAt e (holds_of reached answers closed first arcs dead)

/-- **Safe, and one more property holds.** `older` is the proof of the states, the steps and the refinements as it
is. Start with `safeT_nil`, and add the properties one by one. -/
theorem holdsT {g m scope c ks k all p} (bound : BoundT g m scope c) (older : SafeT g m scope ks)
    (starts : c.base.starts.all all.has = true) (body : Clean c.base all all) (h : proves c k all p = true) :
    SafeT g m scope (k :: ks) := by
  obtain ⟨d, b, safe, holds⟩ := older
  cases Except.ok.inj (bound.1.symm.trans b.1)
  refine ⟨c, bound, safe, fun i mem => ?_⟩
  rcases List.mem_cons.mp mem with rfl | mem
  · exact proves_sound (reached_mem starts body) h
  · exact holds i mem

/-- The same from the start, for a model without step properties. One with constraints judges no property. -/
theorem closedT {g m scope c k all p} (bound : BoundT g m scope c)
    (free : c.refined.steps.context.constraints = [] ∧ c.refined.steps.properties = [])
    (starts : c.base.starts.all all.has = true) (body : Clean c.base all all)
    (first : opensAll c.refined = true) (refines : Refines c.refined all all) (h : proves c k all p = true) :
    SafeT g m scope [k] :=
  holdsT bound ((safeT_nil bound).mpr (closedR (boundR_of_boundT bound) free starts body first refines)) starts body h

/-- No fair behavior goes on from `v`. -/
def stops (c : TemporalContext) (v : V) (p : Proof) : Bool :=
  (p.nodes.number v []).isSome && decide (c.bare.arcs p.nodes = some p.arcs) && Empty.check c.bare.conds p.empty p.arcs

theorem stops_sound {c : TemporalContext} {v p} (h : stops c v p = true) : ¬ c.Continues v := by
  simp only [stops, Bool.and_eq_true, decide_eq_true_eq] at h
  exact stuck_of h.1.1 h.1.2 h.2

/-! ## Failing closed -/

/-- The source is refused, for the reason that a control expects. -/
def refusedT (g : Graph) (m : String) (why : String) : Bool :=
  match readT g m with
  | .error (.gap (.construct w _)) | .error (.gap (.frame w)) | .error (.gap (.name w))
  | .error (.admission w) => w == why
  | _ => false

/-- A model that is refused has no verdict of either kind. -/
theorem silentT {g m why} (h : refusedT g m why = true) :
    (∀ scope ks, ¬ SafeT g m scope ks) ∧ ∀ scope k l, ¬ ViolationT g m scope k l := by
  have none : ∀ c, readT g m ≠ .ok c := by
    intro c e
    simp [refusedT, e] at h
  exact ⟨fun _ _ ⟨c, b, _⟩ => none c b.1, fun _ _ _ ⟨c, b, _⟩ => none c b.1⟩

theorem safeT_one {g m scope c k j} (bound : BoundT g m scope c) (safe : SafeR g m .finite scope)
    (at_ : c.at_ k = some j) (h : c.Holds j) : SafeT g m scope [k] :=
  safeT_of_safeR bound safe fun _ mem => List.mem_singleton.mp mem ▸ holdsAt at_ h

end F0.V11
