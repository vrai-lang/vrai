import FamilyCover
import FamilyWrites
import FamilyPoint
import FamilyBounds
import FamilyRead

/-!
# Safe at every size, from steps of small states

Take any number of atoms and any state that passes the cutoff filter. If its step goes wrong, a few atoms show it: those that
the step acts on, those that decide its guards, and those at which an invariant fails afterwards. `bound` computes how
many that can be from the text of the model. The view of the state on these atoms passes the same filter, and the same step goes wrong there. So it is enough that there is no such small state (`Checked`,
`safe_every`). The filter is either the declared invariants or membership of every worker’s view
in a proposed closure of workers or pairs. Every retained state must satisfy the declared invariants.

The number of atoms of the model is a variable throughout.
-/

namespace F0.V11.Family
open SourceSem (Gap Res)

/-- What the check needs to know of a family of programs: one text, and settings that do not depend on the size. -/
structure Uniform [Elems] (P : Nat → Program) (fs : List Core) (ts : List Act) (next : Nat) (invs : List Nat)
    (stuck : Bool) : Prop where
  funcs : ∀ N, (P N).prog.funcs = fills N fs
  acts : ∀ N, (P N).prog.acts = fillAs N ts
  next : ∀ N, (P N).next = next
  invariants : ∀ N, (P N).invariants = invs
  deadlock : ∀ N, (P N).deadlock = stuck
  terminal : ∀ N, (P N).terminal = none

/-- Every invariant is true. -/
def nice (p : Prog) (invs : List Nat) (v : V) : Bool := invs.all fun i =>
  match eval p budget [] (.call i [.lit v]) with
  | .ok (.bool true) => true
  | _ => false

private def workerCheck (S : Sh) (ps : Peers) (N : Nat) (v : V) :=
  (List.range N).reverse.all fun i => ps.has (point i S v)

/-- The normal cutoff checks preservation of the declared invariants.
Alternatively, check each worker or pair against a finite replay, and check the
declared invariants on every combination that this allows. -/
def retain (P : Nat → Program) (S : Sh) (invs : List Nat) (rows : Replay) (N : Nat) (v : V) : Bool :=
  match rows with
  | .invariants => nice (P N).prog invs v
  | .workers ps => workerCheck S ps N v
  | .pairs peers => peers.keep id S N v
  | .split ps tables =>
    workerCheck S ps N v && tables.keep (tableKey S) S N v

abbrev FilterAt := Nat → V → Bool

/-- Build a larger view by keeping one more atom. -/
def pool (S : Sh) (keep : FilterAt) (rows : Replay) : Nat → List V
  | 0 => match rows with
    | .invariants => (values 0 S).filter (keep 0)
    | .workers ps | .pairs ps | .split ps _ => compact (ps.keys.map (shared S))
  | k + 1 => ((pool S keep rows k).flatMap (ext k S)).filter (keep (k + 1))

/-- Both limits include the first positive size. A broad invariant need
not force the checker to execute the action at the same sizes. -/
structure Limits where
  inv : Nat
  step : Nat

def Limits.size (l : Limits) := max l.inv l.step

def movesWell (p : Program) (keep : V → Bool) (v : V) : Bool := match p.transition v with
  | .done ws false => ws.all keep && !(p.deadlock && ws.isEmpty)
  | _ => false

def stepsWell (p : Program) (keep : V → Bool) (limit : Limits) (size : Nat) (v : V) : Bool :=
  (Nat.blt limit.step size || movesWell p keep v) &&
  (Nat.blt limit.inv size || nice p.prog p.invariants v)

private theorem checked_move {p keep limit size v} (h : stepsWell p keep limit size v = true)
    (le : size ≤ limit.step) : movesWell p keep v = true := by
  rcases Bool.or_eq_true_iff.mp (Bool.and_eq_true_iff.mp h).1 with lt | ok
  · exact absurd (Nat.blt_eq.mp lt) (Nat.not_lt.mpr le)
  · exact ok

def more (S : Sh) (keep : FilterAt) (k : Nat) (u : V) : List V :=
  (ext k S u).filter (keep (k + 1))

/-- The steps go well from all states of `pool` that come from `u` by up to `n` more atoms. -/
def deep (P : Nat → Program) (S : Sh) (keep : FilterAt) (limit : Limits) : Nat → Nat → V → Bool
  | 0, _, _ => true
  | n + 1, k, u => (more S keep k u).all fun w =>
      stepsWell (P (k + 1)) (keep (k + 1)) limit (k + 1) w && deep P S keep limit n (k + 1) w

def startsWell (p : Program) (keep : V → Bool) (init : Nat) : Bool :=
  match run p.prog budget [] (.call init []) with
  | .done vs false => vs.all keep
  | _ => false

/-- The atoms that it takes to see that an invariant is not true. It must take none to see that it is true. -/
def widI (fs : List Core) (S : Sh) : List Nat → Option Nat
  | [] => some 0
  | i :: is => match (nth fs i).bind (wid fs 1000 [S]), widI fs S is with
    | some w, some m => if w.t.getD 0 == 0 then some (max m (max (w.f.getD 0) w.x)) else none
    | _, _ => none

/-- The atoms that it takes to see that a state has no step, if deadlock is checked. -/
def widD (fs : List Core) (ts : List Act) (S : Sh) (next : Nat) (stuck : Bool) : Option Nat :=
  if stuck then (nth ts next).bind (idleBound fs ts S) else some 0

/-- A failed successor filter needs either the witnesses for an invariant
failure or one missing view of a worker or pair. The invariant itself is always checked
on current states, so its full width still enters the bound. -/
def filterWidth (rows : Replay) (i : Nat) : Nat := match rows with
  | .invariants => i
  | .workers _ => 1
  | .pairs _ | .split .. => 2

def Replay.needsWhole : Replay → Bool
  | .invariants => false
  | _ => true

def Replay.separate : Replay → Bool
  | .split .. => true
  | _ => false

/-- One full worker view and a pair of table entries have distinct
failure witnesses. Only the latter can ignore changes to shared fields. -/
def closureCost (fs : List Core) (ts : List Act) (S : Sh) (a : Act) (w : Wa) (m : Nat) (separate : Bool) :=
  let ordinary := Writes.cost false fs ts S a w
  if separate then max (ordinary + 1) (Writes.cost true fs ts S a w + m) else ordinary + m

def nextCost (fs : List Core) (ts : List Act) (S : Sh) (next : Nat) (w : Wa) (m : Nat) (separate : Bool) : Nat :=
  match nth ts next with
  | some a => closureCost fs ts S a w m separate
  | none => w.to + m

def bound (fs : List Core) (ts : List Act) (S : Sh) (next init : Nat) (invs : List Nat) (stuck : Bool) (rows : Replay) : Option Limits :=
  if rows.needsWhole && !S.whole then none else
  match widI fs S invs, (nth ts next).bind (widA fs ts S 1000 [S]), widD fs ts S next stuck, nth ts init with
  | some i, some w, some d, some (.ret e) => match widA fs ts S 1000 [] (.ret e) with
    | some u =>
      let f := filterWidth rows i
      let step := max (nextCost fs ts S next w f rows.separate) w.x
      let start := max (closureCost fs ts S (.ret e) u f rows.separate) u.x
      some ⟨max 1 i, max (max 1 d) (max step start)⟩
    | none => none
  | _, _, _, _ => none

/-- What the kernel evaluates, for sizes up to `b`. The command cuts it in parts (`deep_of`). -/
structure Checked (P : Nat → Program) (S : Sh) (keep : FilterAt) (rows : Replay) (limit : Limits) (init b : Nat) : Prop where
  whole : S.whole = true
  starts : ((List.range b).all fun k => startsWell (P (k + 1)) (keep (k + 1)) init) = true
  steps : (pool S keep rows 0).all (deep P S keep limit b 0) = true

theorem deep_of {P S keep limit n k u ws} (e : more S keep k u = ws)
    (h : (ws.all fun w =>
      stepsWell (P (k + 1)) (keep (k + 1)) limit (k + 1) w && deep P S keep limit n (k + 1) w) = true) :
    deep P S keep limit (n + 1) k u = true := by
  subst e
  exact h

theorem all_of {f : V → Bool} {w ws} (a : f w = true) (b : ws.all f = true) : (w :: ws).all f = true := by
  rw [List.all_cons, a, b]
  rfl

theorem and_of {a b : Bool} (h : a = true) (k : b = true) : (a && b) = true := by rw [h, k]; rfl

theorem steps_of {P S keep rows limit ws b} (e : pool S keep rows 0 = ws) (h : ws.all (deep P S keep limit b 0) = true) :
    (pool S keep rows 0).all (deep P S keep limit b 0) = true := by
  rw [e]
  exact h

theorem Checked.at_ {P S keep rows limit init b} (c : Checked P S keep rows limit init b) :
    ∀ k, k ≤ b → ∀ u ∈ pool S keep rows k, deep P S keep limit (b - k) k u = true
  | 0, _, u, m => List.all_eq_true.mp c.steps u m
  | k + 1, h, w, m => by
    obtain ⟨m, good⟩ := List.mem_filter.mp m
    obtain ⟨u, m, e⟩ := List.mem_flatMap.mp m
    have := c.at_ k (by omega) u m
    rw [show b - k = (b - (k + 1)) + 1 by omega] at this
    exact (Bool.and_eq_true_iff.mp (List.all_eq_true.mp this w (List.mem_filter.mpr ⟨e, good⟩))).2

theorem Checked.small {P S keep rows limit init b} (c : Checked P S keep rows limit init b) (k) (h : k < b) :
    (∀ w ∈ pool S keep rows (k + 1), stepsWell (P (k + 1)) (keep (k + 1)) limit (k + 1) w = true) ∧
    startsWell (P (k + 1)) (keep (k + 1)) init = true := by
  refine ⟨fun w m => ?_, List.all_eq_true.mp c.starts k (List.mem_range.mpr h)⟩
  obtain ⟨m, good⟩ := List.mem_filter.mp m
  obtain ⟨u, m, e⟩ := List.mem_flatMap.mp m
  have := c.at_ k (by omega) u m
  rw [show b - k = (b - (k + 1)) + 1 by omega] at this
  exact (Bool.and_eq_true_iff.mp (List.all_eq_true.mp this w (List.mem_filter.mpr ⟨e, good⟩))).1

/-! ## The view on a few atoms -/

theorem length_le_of_sub : ∀ {xs ys : List Nat}, xs.Nodup → (∀ x ∈ xs, x ∈ ys) → xs.length ≤ ys.length
  | [], _, _, _ => Nat.zero_le _
  | x :: xs, ys, n, h => by
    have n := List.nodup_cons.mp n
    have hx := h x (by simp)
    have := length_le_of_sub (ys := ys.erase x) n.2 fun y hy =>
      (List.mem_erase_of_ne (fun e => n.1 (by rw [← e]; exact hy))).mpr (h y (List.mem_cons_of_mem _ hy))
    rw [List.length_erase_of_mem hx] at this
    have := List.length_pos_of_mem hx
    simp only [List.length_cons]
    omega

theorem keep_few {N : Nat} (pos : 0 < N) {W : List Nat} {b : Nat} (small : ∀ i ∈ W, i < N) (len : W.length ≤ b) (one : 1 ≤ b) :
    ∃ is, Win N is ∧ (∀ i ∈ W, i ∈ is) ∧ ∃ k, k < b ∧ is.length = k + 1 := by
  suffices ∀ W : List Nat, (∀ i ∈ W, i < N) → W.length ≤ b → W ≠ [] → ∃ is, Win N is ∧ (∀ i ∈ W, i ∈ is) ∧ ∃ k, k < b ∧ is.length = k + 1 by
    cases W with
    | nil =>
      obtain ⟨is, a, _, c⟩ := this [0] (by simpa using pos) one (by simp)
      exact ⟨is, a, by simp, c⟩
    | cons x xs => exact this _ small len (by simp)
  intro W small len ne
  have mem : ∀ i, i ∈ (List.range N).filter (fun i => W.contains i) ↔ i < N ∧ i ∈ W := by simp
  have sorted := List.Pairwise.filter (fun i => W.contains i) (List.pairwise_lt_range (n := N))
  refine ⟨(List.range N).filter fun i => W.contains i, ⟨fun i h => ((mem i).mp h).1, sorted⟩, fun i h => (mem i).mpr ⟨small i h, h⟩, ?_⟩
  obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil W ne
  have := List.length_pos_of_mem ((mem x).mpr ⟨small x hx, hx⟩)
  have up := length_le_of_sub (ys := W) (List.nodup_range.filter _) fun i h => ((mem i).mp h).2
  exact ⟨((List.range N).filter fun i => W.contains i).length - 1, by omega, by omega⟩

mutual
/-- If every atom is kept, a flat value is its own view. -/
theorem rel_own {N} : ∀ {s : Sh} {v w}, s.flat = true → Rel N (List.range N) s v w → v = w
  | .range .., _, _, _, h => h.1
  | .bool, _, _, _, h => by
    obtain ⟨b, rfl, rfl⟩ := h
    rfl
  | .atom, _, _, _, h => by
    obtain ⟨j, i, e, rfl, rfl⟩ := h
    have : j = i := by simpa using (List.getElem?_eq_some_iff.mp e).2
    rw [this]
  | .data rows, _, _, f, h => by
    obtain ⟨t, vs, ws, rfl, rfl, h⟩ := h
    rw [relAt_own f h]
  | .set _, _, _, f, _ => by cases f
  | .ordered .., _, _, f, _ => by cases f
  | .covered _, _, _, f, _ => by cases f
  | .table _, _, _, f, _ | .keyed _ _, _, _, f, _ => by cases f
theorem relAt_own {N} : ∀ {rs : List (List Sh)} {t vs ws}, Sh.flatRows rs = true → RelAt N (List.range N) rs t vs ws → vs = ws
  | [], _, _, _, _, h => h.elim
  | r :: _, 0, _, _, f, h => relAll_own (ss := r) (Bool.and_eq_true_iff.mp f).1 h
  | _ :: rs, t + 1, _, _, f, h => relAt_own (rs := rs) (t := t) (Bool.and_eq_true_iff.mp f).2 h
theorem relAll_own {N} : ∀ {ss : List Sh} {vs ws}, Sh.flatAll ss = true → RelAll N (List.range N) ss vs ws → vs = ws
  | [], _, _, _, h => by rw [h.1, h.2]
  | s :: ss, _, _, f, h => by
    obtain ⟨v, w, vs, ws, rfl, rfl, a, b⟩ := h
    have f := Bool.and_eq_true_iff.mp f
    rw [rel_own (s := s) f.1 a, relAll_own (ss := ss) f.2 b]
end

mutual
theorem rel_left {N} : ∀ {s : Sh} {v w}, s.whole = true → Rel N (List.range N) s v w → Fits N s v
  | .range .., _, _, _, h => ⟨rfl, h.2⟩
  | .bool, _, _, _, h => by
    obtain ⟨b, rfl, _⟩ := h
    exact ⟨b, rfl, rfl⟩
  | .atom, _, _, o, _ => by cases o
  | .data rows, _, _, o, h => by
    obtain ⟨t, vs, ws, rfl, _, h⟩ := h
    exact ⟨t, vs, vs, rfl, rfl, relAt_left o h⟩
  | .set s, _, _, o, h => by
    obtain ⟨xs, _, rfl, _, vx, _⟩ := h
    refine ⟨xs, xs, rfl, rfl, vx, by rwa [List.length_range], fun x y r => ?_⟩
    rw [rel_own o r]
  | .ordered .., _, _, o, _ => by cases o
  | .covered _, _, _, o, _ => by cases o
  | .keyed _ s, _, _, o, h => by
    obtain ⟨f, g, rfl, _, h⟩ := h
    exact ⟨f, f, rfl, rfl, fun j hj => rel_left (s := s) o (h j hj)⟩
  | .table s, _, _, o, h => by
    obtain ⟨f, g, rfl, _, h⟩ := h
    refine ⟨f, f, rfl, by rw [List.length_range], fun j i e => ?_⟩
    have : j = i := by simpa using (List.getElem?_eq_some_iff.mp e).2
    subst this
    exact rel_left (s := s) o (h j j e)
theorem relAt_left {N} : ∀ {rs : List (List Sh)} {t vs ws}, Sh.wholeRows rs = true → RelAt N (List.range N) rs t vs ws →
    RelAt N (List.range N) rs t vs vs
  | [], _, _, _, _, h => h.elim
  | r :: _, 0, _, _, o, h => relAll_left (ss := r) (Bool.and_eq_true_iff.mp o).1 h
  | _ :: rs, t + 1, _, _, o, h => relAt_left (rs := rs) (t := t) (Bool.and_eq_true_iff.mp o).2 h
theorem relAll_left {N} : ∀ {ss : List Sh} {vs ws}, Sh.wholeAll ss = true → RelAll N (List.range N) ss vs ws →
    RelAll N (List.range N) ss vs vs
  | [], _, _, _, h => ⟨h.1, h.1⟩
  | s :: ss, _, _, o, h => by
    obtain ⟨v, w, vs, ws, rfl, _, a, b⟩ := h
    have o := Bool.and_eq_true_iff.mp o
    exact ⟨v, v, vs, vs, rfl, rfl, rel_left (s := s) o.1 a, relAll_left (ss := ss) o.2 b⟩
end

/-! ## The invariants on a view -/

section
variable {P : Nat → Program} {fs : List Core} {ts : List Act} {S : Sh} {next init : Nat} {invs : List Nat} {stuck : Bool} {N : Nat}

/-- The evaluator has more fuel than the checks of the text ask for. -/
theorem enough : 1000 ≤ budget - 1 := Nat.le_of_ble_eq_true rfl

theorem enter {p : Prog} {i v b} (h : nth p.funcs i = some b) : eval p budget [] (.call i [.lit v]) = eval p (budget - 1) [v] b := by
  change evCall p (interp p (budget - 1)).ev [] i [.lit v] = _
  simp only [evCall, h]
  rfl

theorem enterA {p : Prog} {i v b} (h : nth p.acts i = some b) : run p budget [] (.call i [.lit v]) = run p (budget - 1) [v] b := by
  change rnCall p (interp p (budget - 1)) [] i [.lit v] = _
  simp only [rnCall, h]
  rfl

theorem enter0 {p : Prog} {i b} (h : nth p.acts i = some b) : run p budget [] (.call i []) = run p (budget - 1) [] b := by
  change rnCall p (interp p (budget - 1)) [] i [] = _
  simp only [rnCall, h]
  rfl

theorem alone {is v w} (r : Rel N is S v w) : RelAll N is [S] [v] [w] := ⟨v, w, [], [], rfl, rfl, r, rfl, rfl⟩

theorem nice_cons {p : Prog} {i is v} : nice p (i :: is) v = true ↔
    eval p budget [] (.call i [.lit v]) = .ok (.bool true) ∧ nice p is v = true := by
  unfold nice
  rw [List.all_cons, Bool.and_eq_true]
  refine and_congr ?_ Iff.rfl
  split
  · rename_i e; simp [e]
  · rename_i no; exact ⟨fun h => (by cases h), fun h => absurd h no⟩

theorem nice_view (T : ∀ N, (P N).prog.funcs = fills N fs) : ∀ {is m}, widI fs S is = some m → ∀ v,
    (nice (P N).prog is v = true → ∀ js, Win N js → ∀ w, Rel N js S v w → nice (P js.length).prog is w = true) ∧
    (nice (P N).prog is v = false → ∃ W : List Nat, W.length ≤ m ∧ (∀ i ∈ W, i < N) ∧ ∀ js, Win N js → (∀ i ∈ W, i ∈ js) →
      ∀ w, Rel N js S v w → nice (P js.length).prog is w = false)
  | [], _, _, v => ⟨fun _ _ _ _ _ => rfl, fun h => by cases h⟩
  | i :: is, m, h, v => by
    unfold widI at h
    split at h <;> try cases h
    rename_i w m' e1 e2
    split at h <;> cases h
    rename_i zero
    have zero : w.t.getD 0 = 0 := by simpa using zero
    obtain ⟨b, hb, hw⟩ := Option.bind_eq_some_iff.mp e1
    have ih := nice_view T e2 v
    have at_ : ∀ M u, eval (P M).prog budget [] (.call i [.lit u]) = eval (P M).prog (budget - 1) [u] (fill M b) :=
      fun M u => enter (by rw [T]; exact nth_fills hb)
    have s := wid_seen (P := fun N => (P N).prog) (N := N) ⟨T⟩ hw (budget - 1) enough [v]
    dsimp only at s
    constructor
    · intro n js W u r
      have n := nice_cons.mp n
      refine nice_cons.mpr ⟨?_, ih.1 n.2 js W u r⟩
      rw [at_] at n ⊢
      rw [n.1] at s
      obtain ⟨k, W', l, len, s⟩ := s
      have l : w.t = some k := l
      rw [l] at zero
      have zero : k = 0 := zero
      have : W' = [] := List.length_eq_zero_iff.mp (by have := len.1; omega)
      subst this
      exact same_true (s js W (fun _ h => by cases h) [u] (alone r))
    · intro n
      by_cases t : eval (P N).prog (budget - 1) [v] (fill N b) = .ok (.bool true)
      · have : nice (P N).prog is v = false := by
          cases e : nice (P N).prog is v
          · rfl
          · rw [nice_cons.mpr ⟨by rw [at_]; exact t, e⟩] at n
            cases n
        obtain ⟨W, len, small, k⟩ := ih.2 this
        refine ⟨W, by omega, small, fun js W sub u r => ?_⟩
        have := k js W sub u r
        cases e : nice (P js.length).prog (i :: is) u
        · rfl
        · rw [(nice_cons.mp e).2] at this
          cases this
      · obtain ⟨k, W, l, len, s⟩ := s
        refine ⟨W, ?_, len.2, fun js W sub u r => ?_⟩
        · have := len.1
          rcases three (eval (P N).prog (budget - 1) [v] (fill N b)) with e | e | ⟨e, _⟩
          · exact absurd e t
          · rw [e] at l
            have l : w.f = some k := l
            simp only [l, Option.getD]
            omega
          · rw [e] at l
            cases l
            omega
        · have s := s js W sub [u] (alone r)
          cases e : nice (P js.length).prog (i :: is) u
          · rfl
          · have := (nice_cons.mp e).1
            rw [at_] at this
            dsimp only at s
            rw [this] at s
            generalize eval (P N).prog (budget - 1) [v] (fill N b) = x at s t
            cases x <;> try exact s.elim
            obtain ⟨c, rfl, e⟩ := s
            cases e
            exact absurd rfl t

/-- A passing view can be restricted further. A failure survives whenever
a witness of width at most m is kept. For separate checks, the failure
either uses one full worker view or depends only on table entries. -/
def LocalFilter (S : Sh) (keep : FilterAt) (m : Nat) (separate : Bool) : Prop :=
  ∀ N v, (keep N v = true → ∀ js, Win N js → ∀ w, Rel N js S v w → keep js.length w = true) ∧
    (keep N v = false → ∃ tables : Bool,
      (tables = true → separate = true ∧ ∀ u, Writes.sameTables S u v → keep N u = false) ∧
      ∃ W : List Nat, W.length ≤ (if separate && !tables then 1 else m) ∧
        (∀ i ∈ W, i < N) ∧ ∀ js, Win N js → (∀ i ∈ W, i ∈ js) →
          ∀ w, Rel N js S v w → keep js.length w = false)

private theorem worker_local (whole : S.whole = true) (ps : Peers) :
    LocalFilter S (workerCheck S ps) 1 false := by
  intro N v
  simp only [workerCheck, List.all_eq_true, List.mem_reverse, List.mem_range, List.all_eq_false]
  constructor
  · intro good js W w r j hj
    have at_ := List.getElem?_eq_getElem hj
    rw [← point_view W at_ whole r]
    exact good _ (W.small _ (List.mem_of_getElem? at_))
  · rintro ⟨i, hi, bad⟩
    refine ⟨false, by simp, [i], Nat.le_refl 1, by simpa using hi, fun js W sub w r => ?_⟩
    obtain ⟨j, at_⟩ := List.mem_iff_getElem?.mp (sub i (by simp))
    exact ⟨j, (List.getElem?_eq_some_iff.mp at_).1, by rwa [← point_view W at_ whole r]⟩

private theorem pair_local (whole : S.whole = true) (rows : Peers) (key : V → V) :
    LocalFilter S (rows.keep key S) 2 false := by
  intro N v
  simp only [Peers.keep, List.all_eq_false, Bool.not_eq_true, List.mem_reverse, List.mem_range]
  simp only [List.all_eq_true, List.mem_reverse, List.mem_range]
  constructor
  · intro good js W w r j hj k hk
    have a := List.getElem?_eq_getElem hj
    have b := List.getElem?_eq_getElem hk
    rw [← rows.view key W a b whole r]
    exact good _ (W.small _ (List.mem_of_getElem? a)) _ (W.small _ (List.mem_of_getElem? b))
  · rintro ⟨x, hx, y, hy, bad⟩
    refine ⟨false, by simp, [x, y], Nat.le_refl 2, ?_, fun js W sub w r => ?_⟩
    · simp [hx, hy]
    obtain ⟨j, a⟩ := List.mem_iff_getElem?.mp (sub x (by simp))
    obtain ⟨k, b⟩ := List.mem_iff_getElem?.mp (sub y (by simp))
    exact ⟨j, (List.getElem?_eq_some_iff.mp a).1, k, (List.getElem?_eq_some_iff.mp b).1,
      by rwa [← rows.view key W a b whole r]⟩

theorem retain_local (T : ∀ N, (P N).prog.funcs = fills N fs) {m} (hi : widI fs S invs = some m)
    (rows : Replay) (ok : (rows.needsWhole && !S.whole) ≠ true) :
    LocalFilter S (retain P S invs rows) (filterWidth rows m) rows.separate := by
  cases rows with
  | invariants =>
    intro N v
    have h := nice_view (N := N) T hi v
    exact ⟨h.1, fun bad => ⟨false, by simp, h.2 bad⟩⟩
  | workers ps =>
    have whole : S.whole = true := by simpa [Replay.needsWhole] using ok
    exact worker_local whole ps
  | pairs ps =>
    have whole : S.whole = true := by simpa [Replay.needsWhole] using ok
    exact pair_local whole ps id
  | split ps ts =>
    have whole : S.whole = true := by simpa [Replay.needsWhole] using ok
    intro N v
    have single := worker_local whole ps N v
    have pair := pair_local whole ts (tableKey S) N v
    change ((workerCheck S ps N v && ts.keep (tableKey S) S N v) = true → _) ∧
      ((workerCheck S ps N v && ts.keep (tableKey S) S N v) = false → _)
    constructor
    · intro good js win w r
      obtain ⟨a, b⟩ := Bool.and_eq_true_iff.mp good
      exact Bool.and_eq_true_iff.mpr ⟨single.1 a js win w r, pair.1 b js win w r⟩
    · intro bad
      cases h : workerCheck S ps N v with
      | false =>
        obtain ⟨_, _, W, len, small, fail⟩ := single.2 h
        refine ⟨false, by simp, W, len, small, fun js win sub w r => ?_⟩
        exact Bool.and_eq_false_iff.mpr (.inl (fail js win sub w r))
      | true =>
        rw [h, Bool.true_and] at bad
        obtain ⟨_, _, W, len, small, fail⟩ := pair.2 bad
        refine ⟨true, fun _ => ⟨rfl, ?_⟩, W, len, small, fun js win sub w r => ?_⟩
        · intro u same
          apply Bool.and_eq_false_iff.mpr
          right
          unfold Peers.keep
          unfold Writes.sameTables at same
          simp only [same]
          exact bad
        · exact Bool.and_eq_false_iff.mpr (.inr (fail js win sub w r))

theorem pool_view {rows m} (locality : LocalFilter S (retain P S invs rows) m rows.separate)
    (whole : S.whole = true) (pos : 0 < N) {v}
    (fits : Fits N S v) (good : retain P S invs rows N v = true) : ∀ n (is : List Nat), is.length = n → Win N is →
      ∃ u, u ∈ pool S (retain P S invs rows) rows n ∧ Rel N is S v u
  | 0, is, len, W => by
    obtain rfl := List.length_eq_zero_iff.mp len
    cases rows with
    | invariants =>
      obtain ⟨u, m, r⟩ := view W whole fits
      exact ⟨u, List.mem_filter.mpr ⟨m, (locality N v).1 good [] W u r⟩, r⟩
    | workers ps =>
      have h := List.all_eq_true.mp good 0 (List.mem_reverse.mpr (List.mem_range.mpr pos))
      exact ⟨_, mem_compact.mpr (List.mem_map.mpr ⟨_, Peers.has_key h, rfl⟩), shared_view whole fits⟩
    | split ps _ =>
      have h := List.all_eq_true.mp (Bool.and_eq_true_iff.mp good).1 0 (List.mem_reverse.mpr (List.mem_range.mpr pos))
      exact ⟨_, mem_compact.mpr (List.mem_map.mpr ⟨_, Peers.has_key h, rfl⟩), shared_view whole fits⟩
    | pairs ps =>
      have i := List.mem_reverse.mpr (List.mem_range.mpr pos)
      have h := List.all_eq_true.mp (List.all_eq_true.mp good 0 i) 0 i
      change ps.has (point 0 S v) = true at h
      exact ⟨_, mem_compact.mpr (List.mem_map.mpr ⟨_, Peers.has_key h, rfl⟩), shared_view whole fits⟩
  | n + 1, is, len, W => by
    rcases List.eq_nil_or_concat is with rfl | ⟨js, i, rfl⟩
    · cases len
    · simp only [List.concat_eq_append, List.length_append, List.length_singleton] at len W ⊢
      have len : js.length = n := by omega
      obtain ⟨u, m, r⟩ := pool_view locality whole pos fits good n js len
        ⟨fun i h => W.small i (List.mem_append_left _ h), (List.pairwise_append.mp W.rising).1⟩
      obtain ⟨w, m', r'⟩ := ext_view W whole fits r
      have good := (locality N v).1 good _ W w r'
      rw [List.length_append, List.length_singleton, len] at good
      rw [len] at m'
      exact ⟨w, List.mem_filter.mpr ⟨List.mem_flatMap.mpr ⟨u, m, m'⟩, good⟩, r'⟩

/-- A sufficient check supplies a view containing all the requested witnesses.
It can include more workers, for example to retain an atom stored in a field.
Only the checker constructing the view needs to know its total size. -/
structure Sufficient (P : Nat → Program) (S : Sh) (keep : FilterAt) (separate : Bool) (limit : Limits) (init b : Nat) : Prop where
  left : ∀ {N v w}, Rel N (List.range N) S v w → Fits N S v
  starts : ((List.range b).all fun k => startsWell (P (k + 1)) (keep (k + 1)) init) = true
  steps : ∀ {m}, LocalFilter S keep m separate → ∀ {N v}, 0 < N → 1 ≤ b → Fits N S v → keep N v = true →
    ∀ js : List Nat, (∀ i ∈ js, i < N) → js.length ≤ b →
      ∃ is, Win N is ∧ (∀ i ∈ js, i ∈ is) ∧ ∃ u, Rel N is S v u ∧
        ∃ size ≤ max 1 js.length, stepsWell (P is.length) (keep is.length) limit size u = true

theorem Checked.sufficient {rows limit b} (c : Checked P S (retain P S invs rows) rows limit init b) :
    Sufficient P S (retain P S invs rows) rows.separate limit init b := by
  refine ⟨fun h => rel_left c.whole h, c.starts, ?_⟩
  intro m locality N v pos one fits good js valid size
  obtain ⟨is, W, sub, k, hk, len⟩ := keep_few pos valid (Nat.le_max_right 1 js.length) (by omega)
  obtain ⟨u, mem, rel⟩ := pool_view locality c.whole pos fits good _ is len W
  exact ⟨is, W, sub, u, rel, k + 1, by omega, by rw [len]; exact (c.small k (by omega)).1 u mem⟩

/-! ## Safe at every size -/

/-- What holds of the states that a run gives, if no view on a few atoms goes wrong. -/
theorem run_well (T : ∀ N, (P N).prog.funcs = fills N fs) (TA : ∀ N, (P N).prog.acts = fillAs N ts)
    (left : ∀ {v w}, Rel N (List.range N) S v w → Fits N S v) {Γ a w i env keep separate}
    (hw : widA fs ts S 1000 Γ a = some w) (locality : LocalFilter S keep i separate)
    {b} (to : closureCost fs ts S a w i separate ≤ b) (x : w.x ≤ b)
    (pre : env.all (keep N) = true)
    (input : (∃ e, a = .ret e) ∨ ∃ v, Γ = [S] ∧ env = [v])
    (own : RelAll N (List.range N) Γ env env)
    (small : ∀ js : List Nat, (∀ i ∈ js, i < N) → js.length ≤ b →
      ∃ is, Win N is ∧ (∀ i ∈ js, i ∈ is) ∧ ∃ env', RelAll N is Γ env env' ∧ env'.all (keep is.length) = true ∧
      ∃ ws, run (P is.length).prog (budget - 1) env' (fillA is.length a) = .done ws false ∧ ws.all (keep is.length) = true) :
    ∃ ws, run (P N).prog (budget - 1) env (fillA N a) = .done ws false ∧ ∀ v ∈ ws, Fits N S v ∧ keep N v = true := by
  have seen := fun e h => widA_seen (P := fun N => (P N).prog) (N := N) ⟨T⟩ TA hw (budget - 1) enough env e h
  dsimp only at seen
  have no : ∀ e, (∀ v, e ≠ .to v) → ¬ Has (run (P N).prog (budget - 1) env (fillA N a)) e := by
    intro e odd h
    obtain ⟨m, W, l, len, s⟩ := seen e h
    have lim : m ≤ b := by
      cases l
      cases e with
      | to v => exact absurd rfl (odd v)
      | _ => exact x
    obtain ⟨is, w, sub, env', r, _, ws, run_, _⟩ := small W len.2 (Nat.le_trans len.1 lim)
    have s := s is w sub env' r
    dsimp only at s
    rw [run_] at s
    cases e with
    | to v => exact absurd rfl (odd v)
    | gap => exact s
    | fault => rcases s with s | s <;> cases s
  have clean : ∃ ws, run (P N).prog (budget - 1) env (fillA N a) = .done ws false := by
    have g := no .gap (by simp)
    have f := no .fault (by simp)
    generalize run (P N).prog (budget - 1) env (fillA N a) = r at g f
    cases r with
    | gap => exact absurd trivial g
    | done ws f' => cases f' with
      | false => exact ⟨ws, rfl⟩
      | true => exact absurd rfl f
  obtain ⟨ws, e⟩ := clean
  refine ⟨ws, e, fun v m => ?_⟩
  obtain ⟨n, W, l, len, s⟩ := seen (.to v) (by rw [e]; exact m)
  cases l
  have fitted : Fits N S v := by
    have := s (List.range N) (Win.all N) (fun i h => List.mem_range.mpr (len.2 i h)) env own
    dsimp only at this
    rw [List.length_range, e] at this
    rcases this with h | ⟨w, r, _⟩
    · cases h
    · exact left r
  refine ⟨fitted, ?_⟩
  · cases n : keep N v
    · obtain ⟨tables, only, W', len', small', s'⟩ := (locality N v).2 n
      have different : tables = true → ∀ x ∈ env, Fits N S x → ¬ Writes.sameTables S x v := by
        intro yes x member _ same
        cases ((only yes).2 x same).symm.trans (List.all_eq_true.mp pre x member)
      obtain ⟨_, W, eq, len, s⟩ := Writes.successor (P := fun N => (P N).prog) ⟨T⟩ TA hw enough input different own
        (u := v) (N := N) (by rw [e]; exact m)
      cases eq
      have lim : (W ++ W').length ≤ b := by
        rw [List.length_append]
        have lt := len.1
        have : tables = true → separate = true := fun h => (only h).1
        cases separate <;> cases tables <;> simp [closureCost] at to len' this <;> omega
      obtain ⟨is, w, sub, env', r, prev, ws', run_, good⟩ :=
        small _ (fun i h => (List.mem_append.mp h).elim (len.2 i) (small' i)) lim
      have s := s is w (fun i h => sub i (List.mem_append_left _ h)) env' r
      dsimp only at s
      rw [run_] at s
      have fail := s' is w (fun i h => sub i (List.mem_append_right _ h))
      rcases s with (s | ⟨u, r', m'⟩) | ⟨u, m', r'⟩
      · cases s
      · cases (fail u r').symm.trans (List.all_eq_true.mp good u m')
      · cases (fail u (r' fitted)).symm.trans (List.all_eq_true.mp prev u m')
    · rfl

/-- If the state type states a bound, the state keeps it. -/
def Ranged (p : Program) (v : V) : Prop := p.bounded = true → within p.prog.defs typeDepth p.state v = .ok true

theorem slots_nice {p : Program} {v} (b : Ranged p v) (n : nice p.prog p.invariants v = true) :
    ∀ q ∈ p.slots v, q = .verdict .holds := by
  intro q m
  rcases List.mem_append.mp m with m | m
  · split at m
    · rename_i on
      rw [b on] at m
      cases List.mem_singleton.mp m
      rfl
    · cases m
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp m
  have := List.all_eq_true.mp n i hi
  split at this
  · rename_i e
    rw [e]
    rfl
  · cases this

theorem firstIndex_none {f : SourceSem.Pred → Bool} : ∀ {xs : List SourceSem.Pred} {n}, (∀ x ∈ xs, f x = false) → SourceSem.firstIndex f n xs = none
  | [], _, _ => rfl
  | x :: xs, n, h => by
    unfold SourceSem.firstIndex
    rw [h x (by simp)]
    exact firstIndex_none fun y hy => h y (List.mem_cons_of_mem _ hy)

theorem look_nice {p : Program} {v ws} (b : Ranged p v) (z : p.terminal = none) (d : (p.deadlock && ws.isEmpty) = false) (n : nice p.prog p.invariants v = true)
    (t : p.transition v = .done ws false) : p.look v = .ok (ws, none) := by
  have hold := slots_nice b n
  have g : (p.slots v).find? SourceSem.isGap = none := List.find?_eq_none.mpr fun q m => by
    rw [hold q m]
    exact fun h => by cases h
  have fault : SourceSem.firstIndex (· == .verdict .faults) 0 (p.slots v) = none := firstIndex_none fun q m => by
    rw [hold q m]; rfl
  have fails : SourceSem.firstIndex (· == .verdict .fails) 0 (p.slots v) = none := firstIndex_none fun q m => by
    rw [hold q m]; rfl
  unfold Program.look
  simp only [t, g, fault, fails, z, d]
  rfl

theorem safe_every {K : Nat → List Constraint} (U : Uniform P fs ts next invs stuck) (free : ∀ N, K N = [])
    (ranges : ∀ N, boundsCovered (P N) S = true)
    {rows b} (hb : bound fs ts S next init invs stuck rows = some b)
    (c : Sufficient P S (retain P S invs rows) rows.separate b init b.size) : ∀ N, 0 < N → SafeAt P K init N := by
  intro N pos
  unfold bound at hb
  split at hb <;> try cases hb
  rename_i allowed
  split at hb <;> try cases hb
  rename_i i w d e hi hw hd he
  split at hb
  case h_2 => cases hb
  rename_i u hu
  obtain ⟨a, ha, hw⟩ := Option.bind_eq_some_iff.mp hw
  have hb := Option.some.inj hb
  simp only [nextCost, ha] at hb
  subst b
  let step := max (max 1 d) (max (max (closureCost fs ts S a w (filterWidth rows i) rows.separate) w.x)
    (max (closureCost fs ts S (.ret e) u (filterWidth rows i) rows.separate) u.x))
  change Sufficient P S _ rows.separate ⟨max 1 i, step⟩ init (max (max 1 i) step) at c
  have locality := retain_local U.funcs hi rows allowed
  have nextAt : ∀ M v, (P M).transition v = run (P M).prog (budget - 1) [v] (fillA M a) := fun M v => by
    unfold Program.transition
    rw [U.next]
    exact enterA (by rw [U.acts]; exact nth_fillAs ha)
  have initAt : ∀ M, run (P M).prog budget [] (.call init []) = run (P M).prog (budget - 1) [] (fillA M (.ret e)) := fun M =>
    enter0 (by rw [U.acts]; exact nth_fillAs he)
  obtain ⟨vs, hvs, start⟩ := run_well (N := N) U.funcs U.acts c.left (b := step) (env := []) hu locality
    (by omega) (by omega) rfl (.inl ⟨_, rfl⟩) ⟨rfl, rfl⟩ fun js valid size => by
      obtain ⟨is, W, sub, k, hk, len⟩ := keep_few pos valid size (by omega)
      refine ⟨is, W, sub, [], ⟨rfl, rfl⟩, rfl, ?_⟩
      have := List.all_eq_true.mp c.starts k (List.mem_range.mpr (by omega))
      rw [← len] at this
      unfold startsWell at this
      split at this
      · rename_i ws h
        exact ⟨ws, by rw [← initAt]; exact h, this⟩
      · cases this
  refine ⟨vs, by rw [initAt]; exact hvs, ?_, ?_⟩
  · rw [show budget - 1 = budget - 2 + 1 from rfl] at hvs
    change Run.after (eval (P N).prog (budget - 2) [] (fill N e)) (fun v => .done [v] false) = _ at hvs
    generalize eval (P N).prog (budget - 2) [] (fill N e) = r at hvs
    cases r <;> cases hvs
    rfl
  · unfold Context.Safe
    simp only [free]
    refine inductionSafe (fun v => Fits N S v ∧ retain P S invs rows N v = true) (fun v h => start v (mem_compact.mp h)) ?_
    rintro v ⟨fits, good⟩
    obtain ⟨ws, hws, ok⟩ := run_well (N := N) U.funcs U.acts c.left (b := step) (env := [v]) hw locality (by omega) (by omega) (by simp [good])
      (.inr ⟨v, rfl, rfl⟩) (alone fits) fun js valid size => by
        obtain ⟨is, W, sub, u, r, charge, leCharge, test⟩ := c.steps locality pos (by omega) fits good js valid (by omega : js.length ≤ max (max 1 i) step)
        refine ⟨is, W, sub, [u], alone r, by simp [(locality N v).1 good is W u r], ?_⟩
        have := checked_move test (show charge ≤ step by omega)
        unfold movesWell at this
        split at this
        · rename_i ws h
          exact ⟨ws, by rw [← nextAt]; exact h, (Bool.and_eq_true_iff.mp this).1⟩
        · cases this
    have moves : ((P N).deadlock && ws.isEmpty) = false := by
      rw [U.deadlock]
      cases stuck with
      | false => rfl
      | true =>
        cases ws with
        | cons => rfl
        | nil =>
          simp only [widD, ite_true, ha, Option.bind_some] at hd
          obtain ⟨m, W, l, len, s⟩ := idleBound_seen (P := fun N => (P N).prog) ⟨U.funcs⟩ U.acts fits hd enough hws
          cases l
          obtain ⟨is, w, sub, u, r, charge, leCharge, test⟩ :=
            c.steps locality pos (by omega) fits good W len.2 (Nat.le_trans len.1 (by omega : d ≤ max (max 1 i) step))
          have := checked_move test (show charge ≤ step by have := len.1; omega)
          unfold movesWell at this
          rw [U.deadlock] at this
          have s := s is w sub [u] (alone r)
          dsimp only at s
          rw [← nextAt] at s
          rcases s with s | s
          · generalize (P is.length).transition u = x at s this
            cases x with
            | gap => cases this
            | done => cases s
          · rw [s] at this
            cases this
    have inBounds : Ranged (P N) v := by
      intro on
      have check := ranges N
      simp only [boundsCovered, on, Bool.not_true, Bool.false_or] at check
      exact Bounds.check_ok check fits typeDepth (by decide)
    refine ⟨ws, look_nice (p := { P N with starts := compact vs }) inBounds (U.terminal N) moves ?_ ?_, ok⟩
    · change nice (P N).prog (P N).invariants v = true
      rw [U.invariants]
      cases h : nice (P N).prog invs v with
      | true => rfl
      | false =>
        obtain ⟨js, len, lt, bad⟩ := (nice_view U.funcs hi v).2 h
        obtain ⟨is, W, sub, u, rel, size, small, test⟩ :=
          c.steps locality pos (by omega) fits good js lt (Nat.le_trans len (by omega : i ≤ max (max 1 i) step))
        have ok := (Bool.and_eq_true_iff.mp test).2
        rw [U.invariants, bad is W sub u rel, Bool.or_false] at ok
        have := Nat.blt_eq.mp ok
        change max 1 i < size at this
        omega
    · change (P N).transition v = _
      rw [nextAt]
      exact hws
end

end F0.V11.Family
