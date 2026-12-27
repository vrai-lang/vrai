import FamilySafe
import SymSound

/-!
# Finite cells for a cutoff view

A record or total map need not be enumerated as one large domain. Each field or
entry gets its own cells. Every concrete view has a simultaneous assignment,
including fields that a particular transition never reads.
-/

namespace F0.V11.Family.Cells
open Sym

structure Layout (α : Type) where
  doms : List Dom
  make : Nat → α

def Reads (ρ : Nat → V) (a : Nat) (ws : List V) : Prop :=
  ∀ i v, ws[i]? = some v → ρ (a + i) = v

def Covers {α β : Type} (f : (Nat → V) → α → β) (l : Layout α) (v : β) : Prop :=
  ∃ ws, Fill l.doms ws ∧ ∀ ρ a, Reads ρ a ws → f ρ (l.make a) = v

theorem assignment {l : Layout Sv} {v} (h : Covers Sv.inst l v) :
    ∃ ρ, (Cube.mk l.doms []).Sat ρ ∧ (l.make 0).inst ρ = v := by
  obtain ⟨ws, fill, ok⟩ := h
  let ρ := fun i : Nat => (ws[i]?).getD (V.bool false)
  have read : Reads ρ 0 ws := by
    intro i w e
    simp [ρ, e]
  refine ⟨ρ, ⟨?_, by simp⟩, ok ρ 0 read⟩
  intro i d e
  obtain ⟨w, eq, has⟩ := fill.nth (ρ := ρ) e
  rw [nth_get] at eq
  rwa [show ρ i = w by simpa using read i w eq]

theorem fill_append {ds es vs ws} (left : Fill ds vs) (right : Fill es ws) :
    Fill (ds ++ es) (vs ++ ws) ∧ ds.length = vs.length := by
  induction left with
  | nil => exact ⟨right, rfl⟩
  | int _ ih => exact ⟨.int ih.1, congrArg Nat.succ ih.2⟩
  | any _ ih => exact ⟨.any ih.1, congrArg Nat.succ ih.2⟩
  | cons h _ ih => exact ⟨.cons h ih.1, congrArg Nat.succ ih.2⟩

def cons (x : Layout Sv) (xs : Layout (List Sv)) : Layout (List Sv) :=
  ⟨x.doms ++ xs.doms, fun a => x.make a :: xs.make (a + x.doms.length)⟩

theorem covers_cons {x xs v vs} (h : Covers Sv.inst x v) (t : Covers insts xs vs) :
    Covers insts (cons x xs) (v :: vs) := by
  obtain ⟨ws, a, r⟩ := h
  obtain ⟨us, b, s⟩ := t
  obtain ⟨f, len⟩ := fill_append a b
  refine ⟨ws ++ us, f, ?_⟩
  intro ρ i read
  have left : Reads ρ i ws := by
    intro j w e
    exact read j w (by rwa [List.getElem?_append_left (List.getElem?_eq_some_iff.mp e).1])
  have right : Reads ρ (i + x.doms.length) us := by
    intro j w e
    rw [len, Nat.add_assoc]
    apply read
    rwa [List.getElem?_append_right (by omega), Nat.add_sub_cancel_left]
  simp only [cons, insts, r ρ i left, s ρ _ right]

def nil : Layout (List Sv) := ⟨[], fun _ => []⟩
theorem covers_nil : Covers insts nil [] := ⟨[], .nil, fun _ _ _ => rfl⟩

def entries (x : Layout Sv) : Nat → Nat → Layout (List Sv)
  | _, 0 => nil
  | a, n + 1 => cons ⟨x.doms, fun i => .con 0 [.val (atomV a), x.make i]⟩ (entries x (a + 1) n)

theorem covers_entries {vs x} (h : ∀ v ∈ vs, Covers Sv.inst x v) :
    ∀ {a n ws}, ws ∈ tabs vs a n → Covers insts (entries x a n) ws
  | _, 0, ws, m => by
    obtain rfl : ws = [] := List.mem_singleton.mp m
    exact covers_nil
  | a, n + 1, _, m => by
    obtain ⟨v, mem, t⟩ := List.mem_flatMap.mp m
    obtain ⟨ws, tail, rfl⟩ := List.mem_map.mp t
    refine covers_cons ?_ (covers_entries h tail)
    obtain ⟨us, f, r⟩ := h v mem
    refine ⟨us, f, fun ρ i read => ?_⟩
    exact congrArg (pairOf (atomV a)) (r ρ i read)

def wrap (f : List Sv → Sv) (xs : Layout (List Sv)) : Layout Sv :=
  ⟨xs.doms, fun a => f (xs.make a)⟩

/-- Keep each possible element in its original position, gated by one
Boolean cell. In particular no equality test or sort is involved. -/
def selection (vs : List V) : Layout Sv :=
  ⟨vs.map fun _ => .fin [.bool false, .bool true],
    fun i => .pick ((List.range' i vs.length).map Bit.cell) (vs.map Sv.val)⟩

theorem covers_selection : ∀ {vs ws}, ws ∈ subs vs → Covers Sv.inst (selection vs) (.list ws)
  | [], ws, m => by
    obtain rfl : ws = [] := List.mem_singleton.mp m
    exact ⟨[], .nil, fun _ _ _ => rfl⟩
  | x :: xs, ws, m => by
    have choose (b : Bool) (tail : List V) (h : tail ∈ subs xs) :
        Covers Sv.inst (selection (x :: xs)) (.list (if b then x :: tail else tail)) := by
      obtain ⟨bs, fill, eq⟩ := covers_selection h
      refine ⟨.bool b :: bs, .cons (by cases b <;> simp) fill, ?_⟩
      intro ρ a read
      have hd : ρ a = .bool b := read 0 _ rfl
      have rest : Reads ρ (a + 1) bs := by
        intro j v e
        rw [show a + 1 + j = a + (j + 1) by omega]
        exact read (j + 1) v e
      have ih := eq ρ _ rest
      simp only [selection, Sv.inst] at ih
      simp only [selection, List.length_cons, List.range'_succ, List.map_cons, Sv.inst, Bit.inst, hd, insts, pickOf,
        V.list.inj ih]
      cases b <;> rfl
    rcases List.mem_append.mp m with h | h
    · exact choose false _ h
    · obtain ⟨tail, mem, rfl⟩ := List.mem_map.mp h
      exact choose true _ mem

mutual
def layout (k : Nat) : Sh → Layout Sv
  | .data [ss] => wrap (.con 0) (fields k ss)
  | .set s => selection (setView s (values k s))
  | .table s => wrap .list (entries (layout k s) 0 k)
  | .keyed m s => wrap .list (entries (layout k s) 0 m)
  | s => ⟨[.fin (values k s)], Sv.cell⟩
def fields (k : Nat) : List Sh → Layout (List Sv)
  | [] => nil
  | s :: ss => cons (layout k s) (fields k ss)
end

theorem covers_cell {vs : List V} {v} (m : v ∈ vs) :
    Covers Sv.inst ⟨[.fin vs], Sv.cell⟩ v := by
  refine ⟨[v], .cons m .nil, fun ρ a read => ?_⟩
  exact read 0 v rfl

theorem covers_map {vs x n v} (h : ∀ v ∈ vs, Covers Sv.inst x v)
    (m : v ∈ (tabs vs 0 n).map V.list) : Covers Sv.inst (wrap .list (entries x 0 n)) v := by
  obtain ⟨ws, mem, rfl⟩ := List.mem_map.mp m
  obtain ⟨us, f, r⟩ := covers_entries h mem
  exact ⟨us, f, fun ρ i read => congrArg V.list (r ρ i read)⟩

mutual
theorem covers_layout (k : Nat) : ∀ s v, v ∈ values k s → Covers Sv.inst (layout k s) v
  | .data [ss], _, m => by
    simp only [values, valuesAt, List.append_nil, List.mem_map] at m
    obtain ⟨ws, m, rfl⟩ := m
    obtain ⟨us, f, r⟩ := covers_fields k ss ws m
    exact ⟨us, f, fun ρ i read => congrArg (V.con 0) (r ρ i read)⟩
  | .set _, _, m => by
    obtain ⟨xs, mem, rfl⟩ := List.mem_map.mp m
    exact covers_selection mem
  | .table s, _, m => covers_map (covers_layout k s) m
  | .keyed _ s, _, m => covers_map (covers_layout k s) m
  | .ordered .., _, m | .covered _, _, m | .data [], _, m | .data (_ :: _ :: _), _, m | .bool, _, m | .range .., _, m | .atom, _, m => covers_cell m
theorem covers_fields (k : Nat) : ∀ ss ws, ws ∈ valuesAll k ss → Covers insts (fields k ss) ws
  | [], ws, m => by
    obtain rfl : ws = [] := List.mem_singleton.mp m
    exact covers_nil
  | s :: ss, _, m => by
    obtain ⟨v, mem, t⟩ := List.mem_flatMap.mp m
    obtain ⟨ws, tail, rfl⟩ := List.mem_map.mp t
    exact covers_cons (covers_layout k s v mem) (covers_fields k ss ws tail)
end

/-! ## Atoms stored in the state

A direct reference cannot be projected away. Count the places that can
hold one, then retain the actual occupants along with the step witnesses.
A sum uses only one constructor. Fields of a record can all be occupied.
A fixed map can occupy all its entries simultaneously. A map with a
varying number of rows still needs a view of every retained row. -/

mutual
def slots : Sh → Option Nat
  | .atom => some 1
  | .data rs => slotsAt rs
  | .keyed m s => (slots s).map (m * ·)
  | s => if s.whole then some 0 else none
def slotsAt : List (List Sh) → Option Nat
  | [] => some 0
  | r :: rs => (slotsAll r).bind fun x => (slotsAt rs).map (max x)
def slotsAll : List Sh → Option Nat
  | [] => some 0
  | s :: ss => (slots s).bind fun x => (slotsAll ss).map (x + ·)
end

/-- A list of at most `n` atoms that suffices for every larger view. -/
def Saved (N n : Nat) (p : List Nat → Prop) : Prop :=
  ∃ js : List Nat, js.length ≤ n ∧ (∀ i ∈ js, i < N) ∧
    ∀ is, Win N is → (∀ i ∈ js, i ∈ is) → p is

theorem Saved.more {N n m} {p q : List Nat → Prop} (h : Saved N n p) (le : n ≤ m)
    (f : ∀ is, p is → q is) : Saved N m q := by
  obtain ⟨js, len, lt, see⟩ := h
  exact ⟨js, Nat.le_trans len le, lt, fun is W sub => f is (see is W sub)⟩

theorem Saved.both {N a b} {p q r : List Nat → Prop} (x : Saved N a p) (y : Saved N b q)
    (f : ∀ is, p is → q is → r is) : Saved N (a + b) r := by
  obtain ⟨xs, lx, tx, hx⟩ := x
  obtain ⟨ys, ly, ty, hy⟩ := y
  refine ⟨xs ++ ys, by rw [List.length_append]; exact Nat.add_le_add lx ly,
    fun i h => (List.mem_append.mp h).elim (tx i) (ty i), fun is W sub => ?_⟩
  exact f is (hx is W fun i h => sub i (List.mem_append_left _ h))
    (hy is W fun i h => sub i (List.mem_append_right _ h))

theorem Saved.all {N n} {P : Nat → List Nat → Prop} (m : Nat)
    (h : ∀ j, j < m → Saved N n (P j)) :
    Saved N (m * n) (fun is => ∀ j, j < m → P j is) := by
  induction m with
  | zero => exact ⟨[], Nat.zero_le _, by simp, fun _ _ _ _ hj => by omega⟩
  | succ m ih =>
    rw [Nat.succ_mul]
    refine (ih fun j hj => h j (by omega)).both (h m (Nat.lt_succ_self _)) ?_
    intro is early last j hj
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hj) with rfl | lt
    · exact last
    · exact early j lt

private theorem whole_saved {N n} {s : Sh} {v w}
    (h : (if s.whole then some 0 else none) = some n) (r : Rel N (List.range N) s v w) :
    Fits N s v ∧ Saved N n (fun is => ∃ u, u ∈ values is.length s ∧ Rel N is s v u) := by
  split at h <;> cases h
  rename_i whole
  have fits := rel_left whole r
  exact ⟨fits, [], Nat.le_refl _, by simp, fun _ W _ => view W whole fits⟩

mutual
theorem saved {N} : ∀ {s : Sh} {n v w}, slots s = some n → Rel N (List.range N) s v w →
    Fits N s v ∧ Saved N n (fun is => ∃ u, u ∈ values is.length s ∧ Rel N is s v u)
  | .atom, _, _, _, h, r => by
    cases h
    have eq := rel_own (s := .atom) rfl r
    subst eq
    refine ⟨r, ?_⟩
    obtain ⟨j, i, at_, rfl, _⟩ := r
    have lt := List.mem_range.mp (List.mem_of_getElem? at_)
    refine ⟨[i], Nat.le_refl _, by simpa using lt, fun is _ sub => ?_⟩
    obtain ⟨k, hk⟩ := List.mem_iff_getElem?.mp (sub i List.mem_cons_self)
    have rel : Rel N is .atom (atomV i) (atomV k) := ⟨k, i, hk, rfl, rfl⟩
    exact ⟨_, rel_values (s := .atom) rfl rel, rel⟩
  | .data rs, _, _, _, h, r => by
    obtain ⟨t, vs, ws, rfl, _, r⟩ := r
    obtain ⟨fits, keep⟩ := savedAt (a := 0) h r
    refine ⟨⟨t, vs, vs, rfl, rfl, fits⟩, keep.more (Nat.le_refl _) ?_⟩
    rintro is ⟨us, m, rel⟩
    exact ⟨.con t us, by simpa only [values, Nat.zero_add] using m, t, vs, us, rfl, rfl, rel⟩
  | .keyed m s, _, _, _, h, r => by
    obtain ⟨n, hn, rfl⟩ := Option.map_eq_some_iff.mp h
    obtain ⟨f, g, rfl, _, row⟩ := r
    have each := fun j hj => saved (s := s) hn (row j hj)
    refine ⟨⟨f, f, rfl, rfl, fun j hj => (each j hj).1⟩, ?_⟩
    have all := Saved.all (P := fun j is => ∃ u, u ∈ values is.length s ∧ Rel N is s (f j) u)
      m fun j hj => (each j hj).2
    exact all.more (Nat.le_refl _) fun _ keep => viewKeyed keep
  | .bool, _, _, _, h, r | .range .., _, _, _, h, r | .set _, _, _, _, h, r | .table _, _, _, _, h, r
  | .ordered .., _, _, _, h, r | .covered _, _, _, _, h, r => whole_saved h r
theorem savedAt {N} : ∀ {rs : List (List Sh)} {n t a vs ws}, slotsAt rs = some n →
    RelAt N (List.range N) rs t vs ws → RelAt N (List.range N) rs t vs vs ∧
      Saved N n (fun is => ∃ us, V.con (a + t) us ∈ valuesAt is.length a rs ∧ RelAt N is rs t vs us)
  | [], _, _, _, _, _, _, r => r.elim
  | row :: rs, _, 0, a, _, _, h, r => by
    obtain ⟨x, hx, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨y, _, rfl⟩ := Option.map_eq_some_iff.mp h
    obtain ⟨fits, keep⟩ := savedAll (ss := row) hx r
    refine ⟨fits, keep.more (Nat.le_max_left _ _) ?_⟩
    rintro is ⟨us, m, rel⟩
    exact ⟨us, by simp only [valuesAt, List.mem_append, List.mem_map]; exact .inl ⟨_, m, rfl⟩, rel⟩
  | _ :: rs, _, t + 1, a, _, _, h, r => by
    obtain ⟨x, _, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨y, hy, rfl⟩ := Option.map_eq_some_iff.mp h
    obtain ⟨fits, keep⟩ := savedAt (rs := rs) (t := t) (a := a + 1) hy r
    refine ⟨fits, keep.more (Nat.le_max_right _ _) ?_⟩
    rintro is ⟨us, m, rel⟩
    refine ⟨us, ?_, rel⟩
    rw [show a + (t + 1) = a + 1 + t by omega]
    exact List.mem_append_right _ m
theorem savedAll {N} : ∀ {ss : List Sh} {n vs ws}, slotsAll ss = some n →
    RelAll N (List.range N) ss vs ws → RelAll N (List.range N) ss vs vs ∧
      Saved N n (fun is => ∃ us, us ∈ valuesAll is.length ss ∧ RelAll N is ss vs us)
  | [], _, _, _, _, r => by
    exact ⟨⟨r.1, r.1⟩, [], Nat.zero_le _, by simp, fun _ _ _ => ⟨[], by simp [valuesAll], r.1, rfl⟩⟩
  | s :: ss, _, _, _, h, r => by
    obtain ⟨x, hx, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨y, hy, rfl⟩ := Option.map_eq_some_iff.mp h
    obtain ⟨v, w, vs, ws, rfl, _, a, b⟩ := r
    obtain ⟨f, first⟩ := saved (s := s) hx a
    obtain ⟨g, rest⟩ := savedAll (ss := ss) hy b
    refine ⟨⟨v, v, vs, vs, rfl, rfl, f, g⟩, first.both rest ?_⟩
    rintro is ⟨u, m, r⟩ ⟨us, m', r'⟩
    refine ⟨u :: us, ?_, v, u, vs, us, rfl, rfl, r, r'⟩
    simp only [valuesAll, List.mem_flatMap, List.mem_map]
    exact ⟨u, m, us, m', rfl⟩
end

end F0.V11.Family.Cells
