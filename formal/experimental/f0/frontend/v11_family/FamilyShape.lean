import FamilyReader

/-!
# A state of many atoms, seen from a few of them

A state of a model with `N` atoms holds maps and sets over all of them. A step reads and writes them at the atoms it
names. `Rel N is s v w` says that `w` is what is left of `v` if only the atoms `is` are kept: they become the atoms
`0, 1, ...` in their order, a map keeps their entries, and a set keeps the elements that mention no other atom.
`s` is the shape of both. A value that is a single atom has a view only if that atom is kept.

`view` gives each state of the right shape its view, and it is one of the finitely many `values`.
-/

namespace F0.V11.Family
open SourceSem (Gap Res)

section
-- Not every lemma mentions an element.
set_option linter.unusedSectionVars false
variable [Elems]

/-- The shape of a value: `atom` is an element of the type that varies, `data` has the arguments of each constructor,
`table` is a map from all workers, and `keyed` is a map from a fixed enumeration. -/
inductive Sh where
  | bool
  | range (lo hi : Int)
  | atom
  | data (rows : List (List Sh))
  | set (s : Sh)
  | table (s : Sh)
  /-- Used only in the idle check. The retained rows must cover all members. -/
  | covered (s : Sh)
  | keyed (size : Nat) (s : Sh)
  /-- A local from a fixed choice. Its list retains the order and all entries. -/
  | ordered (cap : Nat) (s : Sh)

mutual
def Sh.same : Sh → Sh → Bool
  | .bool, .bool | .atom, .atom => true
  | .range a b, .range c d => a == c && b == d
  | .data a, .data b => Sh.sameRows a b
  | .set a, .set b | .table a, .table b | .covered a, .covered b => Sh.same a b
  | .ordered m a, .ordered n b | .keyed m a, .keyed n b => (m == n) && Sh.same a b
  | _, _ => false
def Sh.sameRows : List (List Sh) → List (List Sh) → Bool
  | [], [] => true
  | a :: r, b :: t => Sh.sameAll a b && Sh.sameRows r t
  | _, _ => false
def Sh.sameAll : List Sh → List Sh → Bool
  | [], [] => true
  | a :: r, b :: t => Sh.same a b && Sh.sameAll r t
  | _, _ => false
end

mutual
theorem same_sh : ∀ {s t : Sh}, s.same t = true → s = t
  | .bool, t, h => by cases t <;> first | rfl | cases h
  | .range a b, t, h => by
    cases t with
    | range c d =>
      obtain ⟨lo, hi⟩ := Bool.and_eq_true_iff.mp h
      rw [eq_of_beq lo, eq_of_beq hi]
    | _ => cases h
  | .atom, t, h => by cases t <;> first | rfl | cases h
  | .data a, t, h => by
    cases t with
    | data b => exact congrArg _ (sameRows_sh h)
    | _ => cases h
  | .set a, t, h => by
    cases t with
    | set b => exact congrArg _ (same_sh (s := a) h)
    | _ => cases h
  | .table a, t, h => by
    cases t with
    | table b => exact congrArg _ (same_sh (s := a) h)
    | _ => cases h
  | .covered a, t, h => by
    cases t with
    | covered b => exact congrArg _ (same_sh (s := a) h)
    | _ => cases h
  | .keyed m a, t, h => by
    cases t with
    | keyed n b =>
      obtain ⟨size, rows⟩ := Bool.and_eq_true_iff.mp h
      rw [eq_of_beq size, same_sh (s := a) rows]
    | _ => cases h
  | .ordered m a, t, h => by
    cases t with
    | ordered n b =>
      obtain ⟨size, rows⟩ := Bool.and_eq_true_iff.mp h
      rw [eq_of_beq size, same_sh (s := a) rows]
    | _ => cases h
theorem sameRows_sh : ∀ {a b : List (List Sh)}, Sh.sameRows a b = true → a = b
  | [], b, h => by cases b <;> first | rfl | cases h
  | x :: xs, b, h => by
    cases b with
    | nil => cases h
    | cons y ys =>
      have := Bool.and_eq_true_iff.mp h
      rw [sameAll_sh this.1, sameRows_sh this.2]
theorem sameAll_sh : ∀ {a b : List Sh}, Sh.sameAll a b = true → a = b
  | [], b, h => by cases b <;> first | rfl | cases h
  | x :: xs, b, h => by
    cases b with
    | nil => cases h
    | cons y ys =>
      have := Bool.and_eq_true_iff.mp h
      rw [same_sh this.1, sameAll_sh this.2]
end

/-- The map with the entry `f i` for each of `n` atoms. -/
def tab (n : Nat) (f : Nat → V) : List V := (List.range n).map fun i => pairOf (atomV i) (f i)

mutual
/-- No map and no set inside: a kept value and its view determine each other. -/
def Sh.flat : Sh → Bool
  | .bool | .range .. | .atom => true
  | .data rows => Sh.flatRows rows
  | _ => false
def Sh.flatRows : List (List Sh) → Bool
  | [] => true
  | r :: rs => Sh.flatAll r && Sh.flatRows rs
def Sh.flatAll : List Sh → Bool
  | [] => true
  | s :: ss => s.flat && Sh.flatAll ss
end

/-- The same inclusive range as the source evaluator. It does not depend on the worker count. -/
def rangeEntries (lo hi : Int) : List V :=
  match rangeSet lo hi true with
  | .ok (.list xs) => xs
  | _ => []

mutual
/-- A value of this shape has a view whatever atoms are kept: single atoms occur in it only inside a set. -/
def Sh.whole : Sh → Bool
  | .bool | .range .. => true
  | .atom => false
  | .data rows => Sh.wholeRows rows
  | .set s => s.flat
  | .table s | .keyed _ s => s.whole
  | .covered _ | .ordered .. => false
def Sh.wholeRows : List (List Sh) → Bool
  | [] => true
  | r :: rs => Sh.wholeAll r && Sh.wholeRows rs
def Sh.wholeAll : List Sh → Bool
  | [] => true
  | s :: ss => s.whole && Sh.wholeAll ss
end

mutual
/-- A value of this shape that mentions no atom, so that it is its own view. A set must be of a flat shape. -/
def Sh.still : Sh → V → Bool
  | .bool, v => match v with | .bool _ => true | _ => false
  | .range a b, v => mem v (rangeEntries a b)
  | .data rows, v => match v with | .con t vs => Sh.stillAt rows t vs | _ => false
  | .ordered cap s, v => match v with
    | .list xs => decide (xs.length ≤ cap) && xs.all (Sh.still s)
    | _ => false
  | .set s, v => match v with
    | .list xs => (s.flat && xs.all (Sh.still s)) && (!s.whole || (V.list xs).same (.list (toSet xs)))
    | _ => false
  | _, _ => false
def Sh.stillAt : List (List Sh) → Nat → List V → Bool
  | [], _, _ => false
  | r :: _, 0, vs => Sh.stillAll r vs
  | _ :: rs, t + 1, vs => Sh.stillAt rs t vs
def Sh.stillAll : List Sh → List V → Bool
  | [], vs => vs.isEmpty
  | s :: ss, vs => match vs with | v :: vs => Sh.still s v && Sh.stillAll ss vs | [] => false
end

/-! ## The view -/

/-- Membership only relates elements that survive a view. Require every
element, including a discarded one, to fit the element shape. The extra
population sizes let an extension retain members of the smaller view.
Atom sets must be ordered for short-circuiting quantifiers. Fixed
sets must be ordered because the evaluator compares the actual lists. -/
structure SetOf (N : Nat) (s : Sh) (xs : List V) (fits : Nat → V → Prop) : Prop where
  inRange : s = .atom → Ascending xs ∧ ∀ v ∈ xs, v ∈ atoms N
  members : ∀ x ∈ xs, s.flat = true ∧ ∀ k, N ≤ k → fits k x
  ordered : s.whole = true → Ascending xs

/-- Every member of any row has an owner among the retained workers. -/
def Covers (N : Nat) (is : List Nat) (v : V) : Prop :=
  ∀ f, v = .list (tab N f) → ∀ i, i < N → ∀ xs, f i = .list xs →
    ∀ x ∈ xs, ∃ j ∈ is, ∃ ys, f j = .list ys ∧ x ∈ ys

/-- A successful domain and its view have the same elements in the same
order, including repetitions. Faults and gaps pass through separately. -/
def SameList (s : Sh) (cap : Nat) (v w : V) : Prop :=
  ∃ xs : List V, v = .list xs ∧ w = .list xs ∧ xs.length ≤ cap ∧ ∀ x ∈ xs, s.still x = true

mutual
def Rel (N : Nat) (is : List Nat) : Sh → V → V → Prop
  | .bool, v, w => ∃ b, v = .bool b ∧ w = .bool b
  | .range a b, v, w => v = w ∧ v ∈ rangeEntries a b
  | .atom, v, w => ∃ j i, is[j]? = some i ∧ v = atomV i ∧ w = atomV j
  | .data rows, v, w => ∃ t vs ws, v = .con t vs ∧ w = .con t ws ∧ RelAt N is rows t vs ws
  | .set s, v, w => ∃ xs ys, v = .list xs ∧ w = .list ys ∧
      SetOf N s xs (fun k x => Rel k (List.range k) s x x) ∧
      SetOf is.length s ys (fun k y => Rel k (List.range k) s y y) ∧
      ∀ x y, Rel N is s x y → (x ∈ xs ↔ y ∈ ys)
  | .table s, v, w => ∃ f g, v = .list (tab N f) ∧ w = .list (tab is.length g) ∧
      ∀ j i, is[j]? = some i → Rel N is s (f i) (g j)
  | .ordered cap s, v, w => SameList s cap v w
  | .covered s, v, w => Covers N is v ∧
      ∃ f g, v = .list (tab N f) ∧ w = .list (tab is.length g) ∧
        ∀ j i, is[j]? = some i → Rel N is s (f i) (g j)
  | .keyed m s, v, w => ∃ f g, v = .list (@tab atomElems m f) ∧ w = .list (@tab atomElems m g) ∧
      ∀ j, j < m → Rel N is s (f j) (g j)
def RelAt (N : Nat) (is : List Nat) : List (List Sh) → Nat → List V → List V → Prop
  | [], _, _, _ => False
  | r :: _, 0, vs, ws => RelAll N is r vs ws
  | _ :: rs, t + 1, vs, ws => RelAt N is rs t vs ws
def RelAll (N : Nat) (is : List Nat) : List Sh → List V → List V → Prop
  | [], vs, ws => vs = [] ∧ ws = []
  | s :: ss, vs, ws => ∃ v w vs' ws', vs = v :: vs' ∧ ws = w :: ws' ∧ Rel N is s v w ∧ RelAll N is ss vs' ws'
end

/-- A value has the shape if it is its own view when every atom is kept. -/
abbrev Fits (N : Nat) (s : Sh) (v : V) : Prop := Rel N (List.range N) s v v

abbrev Member (N : Nat) (s : Sh) (x : V) : Prop :=
  s.flat = true ∧ ∀ k, N ≤ k → Fits k s x

abbrev ValidSet (N : Nat) (s : Sh) (xs : List V) : Prop :=
  SetOf N s xs (fun k => Fits k s)

/-- Some of the atoms, in their order. -/
structure Win (N : Nat) (is : List Nat) : Prop where
  small : ∀ i ∈ is, i < N
  rising : is.Pairwise (· < ·)

theorem Win.unique {N is} (w : Win N is) {j k i : Nat} (a : is[j]? = some i) (b : is[k]? = some i) : j = k := by
  obtain ⟨hj, ej⟩ := List.getElem?_eq_some_iff.mp a
  obtain ⟨hk, ek⟩ := List.getElem?_eq_some_iff.mp b
  have p := List.pairwise_iff_getElem.mp w.rising
  rcases Nat.lt_trichotomy j k with h | h | h
  · have := p j k hj hk h; omega
  · exact h
  · have := p k j hk hj h; omega

theorem Win.all (N : Nat) : Win N (List.range N) :=
  ⟨fun _ h => List.mem_range.mp h, List.pairwise_lt_range⟩

theorem atomV_inj {i j} : atomV i = atomV j ↔ i = j := by
  rw [← cmp_eq, atomV, atomV, Elems.order, ncmp_eq]

mutual
theorem rel_eq {N is} (W : Win N is) : ∀ {s : Sh} {x y x' y'}, s.flat = true → Rel N is s x y → Rel N is s x' y' →
    (x = x' ↔ y = y')
  | .range .., _, _, _, _, _, h, k => by
    obtain ⟨rfl, _⟩ := h
    obtain ⟨rfl, _⟩ := k
    rfl
  | .bool, x, y, x', y', _, h, k => by
    obtain ⟨a, rfl, rfl⟩ := h
    obtain ⟨b, rfl, rfl⟩ := k
    rfl
  | .atom, x, y, x', y', _, h, k => by
    obtain ⟨j, i, e, rfl, rfl⟩ := h
    obtain ⟨j', i', e', rfl, rfl⟩ := k
    rw [atomV_inj, atomV_inj]
    constructor
    · rintro rfl; exact W.unique e e'
    · rintro rfl; exact Option.some.inj (e.symm.trans e')
  | .data rows, x, y, x', y', f, h, k => by
    obtain ⟨t, vs, ws, rfl, rfl, h⟩ := h
    obtain ⟨t', vs', ws', rfl, rfl, k⟩ := k
    simp only [V.con.injEq]
    constructor
    · rintro ⟨rfl, e⟩; exact ⟨rfl, (relAt_eq W f h k).mp e⟩
    · rintro ⟨rfl, e⟩; exact ⟨rfl, (relAt_eq W f h k).mpr e⟩
  | .set _, _, _, _, _, f, _, _ => by cases f
  | .ordered .., _, _, _, _, f, _, _ => by cases f
  | .covered _, _, _, _, _, f, _, _ => by cases f
  | .table _, _, _, _, _, f, _, _ => by cases f
  | .keyed _ _, _, _, _, _, f, _, _ => by cases f
theorem relAt_eq {N is} (W : Win N is) : ∀ {rs : List (List Sh)} {t x y x' y'}, Sh.flatRows rs = true →
    RelAt N is rs t x y → RelAt N is rs t x' y' → (x = x' ↔ y = y')
  | [], _, _, _, _, _, _, h, _ => h.elim
  | _ :: _, 0, _, _, _, _, f, h, k => relAll_eq W (Bool.and_eq_true_iff.mp f).1 h k
  | _ :: rs, t + 1, _, _, _, _, f, h, k => relAt_eq W (rs := rs) (t := t) (Bool.and_eq_true_iff.mp f).2 h k
theorem relAll_eq {N is} (W : Win N is) : ∀ {ss : List Sh} {x y x' y'}, Sh.flatAll ss = true →
    RelAll N is ss x y → RelAll N is ss x' y' → (x = x' ↔ y = y')
  | [], _, _, _, _, _, h, k => by
    obtain ⟨rfl, rfl⟩ := h
    obtain ⟨rfl, rfl⟩ := k
    simp
  | s :: ss, _, _, _, _, f, h, k => by
    obtain ⟨v, w, vs, ws, rfl, rfl, a, b⟩ := h
    obtain ⟨v', w', vs', ws', rfl, rfl, a', b'⟩ := k
    have f := Bool.and_eq_true_iff.mp f
    simp only [List.cons.injEq, rel_eq W (s := s) f.1 a a', relAll_eq W (ss := ss) f.2 b b']
end

/-! ## Values without atoms -/

mutual
/-- A flat element with a view for every restriction has no varying fields. -/
theorem rel_still {N is} : ∀ {s : Sh} {x y}, s.flat = true → s.whole = true → Rel N is s x y →
    s.still x = true ∧ s.still y = true
  | .bool, _, _, _, _, h => by obtain ⟨b, rfl, rfl⟩ := h; exact ⟨rfl, rfl⟩
  | .range .., _, _, _, _, h => by
    obtain ⟨rfl, m⟩ := h
    exact ⟨mem_iff.mpr m, mem_iff.mpr m⟩
  | .atom, _, _, _, h, _ => by cases h
  | .ordered .., _, _, h, _, _ => by cases h
  | .covered _, _, _, h, _, _ => by cases h
  | .keyed _ _, _, _, h, _, _ => by cases h
  | .table _, _, _, h, _, _ | .set _, _, _, h, _, _ => by cases h
  | .data rs, _, _, f, o, h => by
    obtain ⟨t, xs, ys, rfl, rfl, r⟩ := h
    exact relAt_still (rs := rs) f o r
theorem relAt_still {N is} : ∀ {rs : List (List Sh)} {t xs ys},
    Sh.flatRows rs = true → Sh.wholeRows rs = true → RelAt N is rs t xs ys →
      Sh.stillAt rs t xs = true ∧ Sh.stillAt rs t ys = true
  | [], _, _, _, _, _, h => h.elim
  | r :: _, 0, _, _, f, o, h =>
    relAll_still (ss := r) (Bool.and_eq_true_iff.mp f).1 (Bool.and_eq_true_iff.mp o).1 h
  | _ :: rs, t + 1, _, _, f, o, h =>
    relAt_still (rs := rs) (t := t) (Bool.and_eq_true_iff.mp f).2 (Bool.and_eq_true_iff.mp o).2 h
theorem relAll_still {N is} : ∀ {ss : List Sh} {xs ys},
    Sh.flatAll ss = true → Sh.wholeAll ss = true → RelAll N is ss xs ys →
      Sh.stillAll ss xs = true ∧ Sh.stillAll ss ys = true
  | [], _, _, _, _, h => by obtain ⟨rfl, rfl⟩ := h; exact ⟨rfl, rfl⟩
  | s :: ss, _, _, f, o, h => by
    obtain ⟨x, y, xs, ys, rfl, rfl, h, t⟩ := h
    have f := Bool.and_eq_true_iff.mp f
    have o := Bool.and_eq_true_iff.mp o
    obtain ⟨a, b⟩ := rel_still (s := s) f.1 o.1 h
    obtain ⟨c, d⟩ := relAll_still (ss := ss) f.2 o.2 t
    exact ⟨Bool.and_eq_true_iff.mpr ⟨a, c⟩, Bool.and_eq_true_iff.mpr ⟨b, d⟩⟩
end

/- A flat pair is well shaped on both sides, including when more unused
workers are added. The latter is needed when extending a view of a set. -/
mutual
theorem flat_fits {N is a b} (W : Win N is) (ha : N ≤ a) (hb : is.length ≤ b) :
    ∀ {s : Sh} {v w}, s.flat = true → Rel N is s v w → Fits a s v ∧ Fits b s w
  | .bool, _, _, _, h => by obtain ⟨v, rfl, rfl⟩ := h; exact ⟨⟨v, rfl, rfl⟩, ⟨v, rfl, rfl⟩⟩
  | .range .., _, _, _, h => by obtain ⟨rfl, m⟩ := h; exact ⟨⟨rfl, m⟩, ⟨rfl, m⟩⟩
  | .atom, _, _, _, h => by
    obtain ⟨j, i, e, rfl, rfl⟩ := h
    have hi := Nat.lt_of_lt_of_le (W.small i (List.mem_of_getElem? e)) ha
    have hj := Nat.lt_of_lt_of_le (List.getElem?_eq_some_iff.mp e).1 hb
    exact ⟨⟨i, i, List.getElem?_range hi, rfl, rfl⟩, ⟨j, j, List.getElem?_range hj, rfl, rfl⟩⟩
  | .data rs, _, _, f, h => by
    obtain ⟨t, vs, ws, rfl, rfl, r⟩ := h
    obtain ⟨l, r⟩ := flatAt_fits W ha hb (rs := rs) f r
    exact ⟨⟨t, vs, vs, rfl, rfl, l⟩, ⟨t, ws, ws, rfl, rfl, r⟩⟩
  | .ordered .., _, _, f, _ | .table _, _, _, f, _ | .keyed _ _, _, _, f, _ | .covered _, _, _, f, _ | .set _, _, _, f, _ => by cases f
theorem flatAt_fits {N is a b} (W : Win N is) (ha : N ≤ a) (hb : is.length ≤ b) :
    ∀ {rs : List (List Sh)} {t vs ws}, Sh.flatRows rs = true → RelAt N is rs t vs ws →
      RelAt a (List.range a) rs t vs vs ∧ RelAt b (List.range b) rs t ws ws
  | [], _, _, _, _, h => h.elim
  | r :: _, 0, _, _, f, h => flatAll_fits W ha hb (ss := r) (Bool.and_eq_true_iff.mp f).1 h
  | _ :: rs, t + 1, _, _, f, h => flatAt_fits W ha hb (rs := rs) (t := t) (Bool.and_eq_true_iff.mp f).2 h
theorem flatAll_fits {N is a b} (W : Win N is) (ha : N ≤ a) (hb : is.length ≤ b) :
    ∀ {ss : List Sh} {vs ws}, Sh.flatAll ss = true → RelAll N is ss vs ws →
      RelAll a (List.range a) ss vs vs ∧ RelAll b (List.range b) ss ws ws
  | [], _, _, _, h => by obtain ⟨rfl, rfl⟩ := h; exact ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩
  | s :: ss, _, _, f, h => by
    obtain ⟨v, w, vs, ws, rfl, rfl, x, xs⟩ := h
    obtain ⟨f, fs⟩ := Bool.and_eq_true_iff.mp f
    obtain ⟨l, r⟩ := flat_fits W ha hb (s := s) f x
    obtain ⟨ls, rs⟩ := flatAll_fits W ha hb (ss := ss) fs xs
    exact ⟨⟨v, v, vs, vs, rfl, rfl, l, ls⟩, ⟨w, w, ws, ws, rfl, rfl, r, rs⟩⟩
end

theorem member_view {N is s x y} (W : Win N is) (f : Sh.flat s = true) (r : Rel N is s x y) :
    Member N s x ∧ Member is.length s y :=
  ⟨⟨f, fun _ a => (flat_fits W a (Nat.le_refl _) f r).1⟩,
    ⟨f, fun _ b => (flat_fits W (Nat.le_refl _) b f r).2⟩⟩

mutual
theorem still_rel {N is} (W : Win N is) : ∀ {s : Sh} {v}, s.still v = true → Rel N is s v v
  | .range .., _, h => ⟨rfl, mem_iff.mp h⟩
  | .bool, v, h => by
    cases v <;> first | exact ⟨_, rfl, rfl⟩ | cases h
  | .atom, _, h => by cases h
  | .data rows, v, h => by
    cases v <;> first | exact ⟨_, _, _, rfl, rfl, stillAt_rel W h⟩ | cases h
  | .set s, v, h => by
    cases v <;> try cases h
    rename_i xs
    obtain ⟨h, order⟩ := Bool.and_eq_true_iff.mp h
    have h := Bool.and_eq_true_iff.mp h
    have valid : ∀ k, ValidSet k s xs := by
      intro k
      refine ⟨?_, fun x m => ⟨h.1, fun n _ => still_rel (Win.all n) (s := s) (List.all_eq_true.mp h.2 x m)⟩, ?_⟩
      case refine_2 =>
        intro fixed
        simp only [fixed, Bool.not_true, Bool.false_or] at order
        exact (V.list.inj (same_iff.mp order)).symm ▸ toSet_ascending xs
      rintro rfl
      cases xs with
      | nil => simp [Ascending]
      | cons => have := h.2; cases this
    refine ⟨xs, xs, rfl, rfl, valid _, valid _, fun x y r => ?_⟩
    constructor
    · intro m
      exact (rel_eq W h.1 (still_rel W (s := s) (List.all_eq_true.mp h.2 x m)) r).mp rfl ▸ m
    · intro m
      exact (rel_eq W h.1 (still_rel W (s := s) (List.all_eq_true.mp h.2 y m)) r).mpr rfl ▸ m
  | .ordered cap s, v, h => by
    cases v <;> try cases h
    obtain ⟨len, inside⟩ := Bool.and_eq_true_iff.mp h
    exact ⟨_, rfl, rfl, of_decide_eq_true len, List.all_eq_true.mp inside⟩
  | .covered _, _, h => by cases h
  | .table _, _, h => by cases h
  | .keyed _ _, _, h => by cases h
theorem stillAt_rel {N is} (W : Win N is) : ∀ {rs : List (List Sh)} {t vs}, Sh.stillAt rs t vs = true → RelAt N is rs t vs vs
  | [], _, _, h => by cases h
  | r :: _, 0, _, h => stillAll_rel W (ss := r) h
  | _ :: rs, t + 1, _, h => stillAt_rel W (rs := rs) (t := t) h
theorem stillAll_rel {N is} (W : Win N is) : ∀ {ss : List Sh} {vs}, Sh.stillAll ss vs = true → RelAll N is ss vs vs
  | [], vs, h => by
    cases vs with
    | nil => exact ⟨rfl, rfl⟩
    | cons => cases h
  | s :: ss, vs, h => by
    cases vs with
    | nil => cases h
    | cons v vs =>
      have h := Bool.and_eq_true_iff.mp h
      exact ⟨v, v, vs, vs, rfl, rfl, still_rel W (s := s) h.1, stillAll_rel W (ss := ss) h.2⟩
end

/-! ## Every state has a view -/

def subs {α} : List α → List (List α)
  | [] => [[]]
  | x :: xs => let r := subs xs; r ++ r.map (x :: ·)

theorem filter_subs {α} (p : α → Bool) : ∀ xs : List α, xs.filter p ∈ subs xs
  | [] => by simp [subs]
  | x :: xs => by
    have := filter_subs p xs
    simp only [subs, List.filter_cons, List.mem_append, List.mem_map]
    split
    · exact .inr ⟨_, this, rfl⟩
    · exact .inl this

/-- The maps from the atoms `a, a + 1, ...` (`n` of them) to these values. -/
def tabs (vs : List V) : Nat → Nat → List (List V)
  | _, 0 => [[]]
  | a, n + 1 => let r := tabs vs (a + 1) n; vs.flatMap fun v => r.map (pairOf (atomV a) v :: ·)

/-- Put fixed sets into the source evaluator's order, even when the
enumeration of the element shape uses a different order. -/
def setView (s : Sh) (xs : List V) : List V :=
  if s.whole then toSet xs else xs

theorem mem_setView {v s xs} : v ∈ setView s xs ↔ v ∈ xs := by
  unfold setView
  split
  · exact mem_toSet
  · rfl

theorem ordered_setView {s xs} (h : Sh.whole s = true) : Ascending (setView s xs) := by
  rw [setView, ite_eq_left h]
  exact toSet_ascending _

mutual
/-- The values of a shape with `k` atoms. -/
def values (k : Nat) : Sh → List V
  | .bool => [.bool false, .bool true]
  | .range a b => rangeEntries a b
  | .atom => atoms k
  | .data rows => valuesAt k 0 rows
  | .set s => (subs (values k s)).map fun xs => .list (setView s xs)
  | .covered _ | .ordered .. => []
  | .table s => (tabs (values k s) 0 k).map .list
  | .keyed m s => (@tabs atomElems (values k s) 0 m).map .list
def valuesAt (k : Nat) : Nat → List (List Sh) → List V
  | _, [] => []
  | t, r :: rs => (valuesAll k r).map (.con t) ++ valuesAt k (t + 1) rs
def valuesAll (k : Nat) : List Sh → List (List V)
  | [] => [[]]
  | s :: ss => let r := valuesAll k ss; (values k s).flatMap fun v => r.map (v :: ·)
end

theorem mem_tabs {vs : List V} {g : Nat → V} : ∀ {n a}, (∀ i, a ≤ i → i < a + n → g i ∈ vs) →
    (List.range' a n).map (fun i => pairOf (atomV i) (g i)) ∈ tabs vs a n
  | 0, _, _ => by simp [tabs]
  | n + 1, a, h => by
    simp only [tabs, List.range'_succ, List.map_cons, List.mem_flatMap, List.mem_map]
    exact ⟨g a, h a (Nat.le_refl _) (by omega), _, mem_tabs fun i x y => h i (by omega) (by omega), rfl⟩

mutual
/-- The view of a flat value is among the values. -/
theorem rel_values {N is} : ∀ {s : Sh} {v w}, s.flat = true → Rel N is s v w → w ∈ values is.length s
  | .range .., _, _, _, h => by
    obtain ⟨rfl, m⟩ := h
    exact m
  | .bool, _, _, _, h => by
    obtain ⟨b, _, rfl⟩ := h
    cases b <;> simp [values]
  | .atom, _, _, _, h => by
    obtain ⟨j, i, e, _, rfl⟩ := h
    simp only [values, atoms, List.mem_map, List.mem_range]
    exact ⟨j, (List.getElem?_eq_some_iff.mp e).1, rfl⟩
  | .data rows, _, _, f, h => by
    obtain ⟨t, vs, ws, _, rfl, h⟩ := h
    have := relAt_values (a := 0) f h
    simpa only [values, Nat.zero_add] using this
  | .set _, _, _, f, _ => by cases f
  | .ordered .., _, _, f, _ => by cases f
  | .covered _, _, _, f, _ => by cases f
  | .table _, _, _, f, _ => by cases f
  | .keyed _ _, _, _, f, _ => by cases f
theorem relAt_values {N is} : ∀ {rs : List (List Sh)} {t a vs ws}, Sh.flatRows rs = true → RelAt N is rs t vs ws →
    V.con (a + t) ws ∈ valuesAt is.length a rs
  | [], _, _, _, _, _, h => h.elim
  | r :: rs, 0, a, _, _, f, h => by
    simp only [valuesAt, List.mem_append, List.mem_map]
    exact .inl ⟨_, relAll_values (ss := r) (Bool.and_eq_true_iff.mp f).1 h, rfl⟩
  | r :: rs, t + 1, a, _, _, f, h => by
    simp only [valuesAt, List.mem_append]
    have := relAt_values (rs := rs) (t := t) (a := a + 1) (Bool.and_eq_true_iff.mp f).2 h
    rw [show a + (t + 1) = a + 1 + t by omega]
    exact .inr this
theorem relAll_values {N is} : ∀ {ss : List Sh} {vs ws}, Sh.flatAll ss = true → RelAll N is ss vs ws →
    ws ∈ valuesAll is.length ss
  | [], _, _, _, h => by
    obtain ⟨_, rfl⟩ := h
    simp [valuesAll]
  | s :: ss, _, _, f, h => by
    obtain ⟨v, w, vs, ws, _, rfl, a, b⟩ := h
    have f := Bool.and_eq_true_iff.mp f
    simp only [valuesAll, List.mem_flatMap, List.mem_map]
    exact ⟨w, rel_values (s := s) f.1 a, ws, relAll_values (ss := ss) f.2 b, rfl⟩
end

theorem tab_inj {n f g} (h : tab n f = tab n g) : ∀ i, i < n → f i = g i := by
  intro i hi
  have := congrArg (·[i]?) h
  simpa [tab, List.getElem?_map, List.getElem?_range hi, pairOf] using this

private theorem ascending_iff_pairwise : ∀ {xs}, Ascending xs ↔ xs.Pairwise (fun x y => V.cmp x y = .lt)
  | [] => by simp [Ascending]
  | _ :: _ => by rw [Ascending, List.pairwise_cons, ascending_iff_pairwise]

theorem ascending_atoms (k : Nat) : Ascending (atoms k) := by
  rw [ascending_iff_pairwise, atoms, List.pairwise_map]
  simpa only [atomV, Elems.order, ncmp_lt] using (List.pairwise_lt_range (n := k))

private theorem atom_filter (k : Nat) (p : V → Bool) :
    Ascending ((atoms k).filter p) ∧ ∀ v ∈ (atoms k).filter p, v ∈ atoms k := by
  exact ⟨ascending_filter p (ascending_atoms k), fun _ m => (List.mem_filter.mp m).1⟩

mutual
theorem view {N is} (W : Win N is) : ∀ {s : Sh} {v}, s.whole = true → Fits N s v →
    ∃ w, w ∈ values is.length s ∧ Rel N is s v w
  | .range .., v, _, h => ⟨v, h.2, h⟩
  | .bool, _, _, h => by
    obtain ⟨b, rfl, _⟩ := h
    exact ⟨.bool b, by cases b <;> simp [values], b, rfl, rfl⟩
  | .atom, _, o, _ => by cases o
  | .data rows, _, o, h => by
    obtain ⟨t, vs, ws, rfl, e, h⟩ := h
    cases e
    obtain ⟨us, m, r⟩ := viewAt W (a := 0) o h
    exact ⟨.con t us, by simpa only [values, Nat.zero_add] using m, t, vs, us, rfl, rfl, r⟩
  | .set s, _, o, h => by
    obtain ⟨xs, _, rfl, _, vx, _⟩ := h
    classical
    refine ⟨.list (setView s ((values is.length s).filter fun y => decide (∃ x ∈ xs, Rel N is s x y))), ?_,
      xs, _, rfl, rfl, vx, ⟨?_, ?_, ordered_setView⟩, ?_⟩
    · simp only [values, List.mem_map]
      exact ⟨_, filter_subs _ _, rfl⟩
    · rintro rfl; exact atom_filter _ _
    · intro y m
      obtain ⟨x, _, r⟩ := of_decide_eq_true (List.mem_filter.mp (mem_setView.mp m)).2
      exact (member_view W o r).2
    · intro x y r
      simp only [mem_setView, List.mem_filter, decide_eq_true_eq]
      constructor
      · exact fun m => ⟨rel_values o r, x, m, r⟩
      · rintro ⟨_, x', m, r'⟩
        exact (rel_eq W o r r').mpr rfl ▸ m
  | .ordered .., _, o, _ => by cases o
  | .covered _, _, o, _ => by cases o
  | .table s, _, o, h => by
    obtain ⟨f, g, rfl, e, h⟩ := h
    simp only [List.length_range, V.list.injEq] at e
    have each : ∀ i, i < N → ∃ w, w ∈ values is.length s ∧ Rel N is s (f i) w := fun i hi => by
      have := h i i (List.getElem?_range hi)
      rw [← tab_inj e i hi] at this
      exact view W (s := s) o this
    have pick : ∀ j : Nat, ∃ w : V, ∀ i : Nat, is[j]? = some i → w ∈ values is.length s ∧ Rel N is s (f i) w := fun j => by
      cases k : is[j]? with
      | none => exact ⟨.bool false, fun i e => by cases e⟩
      | some i =>
        obtain ⟨w, hw⟩ := each i (W.small i (List.mem_of_getElem? k))
        exact ⟨w, fun i' e => by cases e; exact hw⟩
    obtain ⟨g', hg⟩ := Classical.axiomOfChoice pick
    refine ⟨.list (tab is.length g'), ?_, f, g', rfl, rfl, fun j i e => (hg j i e).2⟩
    simp only [values, List.mem_map]
    refine ⟨_, ?_, rfl⟩
    rw [tab, List.range_eq_range']
    refine mem_tabs fun j _ hj => ?_
    have hj : j < is.length := by omega
    exact (hg j is[j] (List.getElem?_eq_getElem hj)).1
  | .keyed m s, _, o, h => by
    obtain ⟨f, g, rfl, e, h⟩ := h
    have pick : ∀ j, ∃ w, j < m → w ∈ values is.length s ∧ Rel N is s (f j) w := by
      intro j
      by_cases hj : j < m
      · have r := h j hj
        rw [← @tab_inj atomElems m f g (V.list.inj e) j hj] at r
        obtain ⟨w, hw⟩ := view W (s := s) o r
        exact ⟨w, fun _ => hw⟩
      · exact ⟨.bool false, fun h => absurd h hj⟩
    obtain ⟨g', hg⟩ := Classical.axiomOfChoice pick
    refine ⟨.list (@tab atomElems m g'), ?_, f, g', rfl, rfl, fun j hj => (hg j hj).2⟩
    simp only [values, List.mem_map]
    refine ⟨_, ?_, rfl⟩
    unfold tab
    rw [List.range_eq_range']
    exact @mem_tabs atomElems _ g' m 0 fun j _ hj => (hg j (by omega)).1
theorem viewAt {N is} (W : Win N is) : ∀ {rs : List (List Sh)} {t a vs}, Sh.wholeRows rs = true →
    RelAt N (List.range N) rs t vs vs → ∃ ws, V.con (a + t) ws ∈ valuesAt is.length a rs ∧ RelAt N is rs t vs ws
  | [], _, _, _, _, h => h.elim
  | r :: rs, 0, a, _, o, h => by
    obtain ⟨ws, m, k⟩ := viewAll W (ss := r) (Bool.and_eq_true_iff.mp o).1 h
    refine ⟨ws, ?_, k⟩
    simp only [valuesAt, List.mem_append, List.mem_map]
    exact .inl ⟨_, m, rfl⟩
  | r :: rs, t + 1, a, _, o, h => by
    obtain ⟨ws, m, k⟩ := viewAt W (rs := rs) (t := t) (a := a + 1) (Bool.and_eq_true_iff.mp o).2 h
    refine ⟨ws, ?_, k⟩
    simp only [valuesAt, List.mem_append]
    rw [show a + (t + 1) = a + 1 + t by omega]
    exact .inr m
theorem viewAll {N is} (W : Win N is) : ∀ {ss : List Sh} {vs}, Sh.wholeAll ss = true →
    RelAll N (List.range N) ss vs vs → ∃ ws, ws ∈ valuesAll is.length ss ∧ RelAll N is ss vs ws
  | [], _, _, h => ⟨[], by simp [valuesAll], h.1, rfl⟩
  | s :: ss, _, o, h => by
    obtain ⟨v, w, vs, ws, rfl, e, a, b⟩ := h
    cases e
    have o := Bool.and_eq_true_iff.mp o
    obtain ⟨u, m, r⟩ := view W (s := s) o.1 a
    obtain ⟨us, m', r'⟩ := viewAll W (ss := ss) o.2 b
    refine ⟨u :: us, ?_, v, u, vs, us, rfl, rfl, r, r'⟩
    simp only [valuesAll, List.mem_flatMap, List.mem_map]
    exact ⟨u, m, us, m', rfl⟩
end

theorem member_still {n s x} (o : Sh.whole s = true) (m : Member n s x) : s.still x = true :=
  (rel_still m.1 o (m.2 n (Nat.le_refl _))).1

theorem fixed_mem {N is} (W : Win N is) {s : Sh} {xs ys : List V} (o : s.whole = true)
    (a : ∀ x ∈ xs, Member N s x) (b : ∀ y ∈ ys, Member is.length s y)
    (h : ∀ x y, Rel N is s x y → (x ∈ xs ↔ y ∈ ys)) : ∀ x, x ∈ xs ↔ x ∈ ys :=
  fun x => ⟨fun m => (h x x (still_rel W (member_still o (a x m)))).mp m,
    fun m => (h x x (still_rel W (member_still o (b x m)))).mpr m⟩

/-- A fixed set has both the same members and the same strict order. -/
theorem fixed_set_eq {N is} (W : Win N is) {s : Sh} {v w} (c : s.whole = true)
    (r : Rel N is (.set s) v w) : v = w := by
  obtain ⟨xs, ys, rfl, rfl, vx, vy, m⟩ := r
  exact congrArg V.list (ascending_ext (vx.ordered c) (vy.ordered c) (fixed_mem W c vx.2 vy.2 m))

theorem fixed_set_view {N is} (W : Win N is) {s : Sh} {v} (c : s.whole = true)
    (o : s.flat = true) (h : Fits N (.set s) v) : Rel N is (.set s) v v := by
  obtain ⟨_, _, r⟩ := view W (s := .set s) o h
  rwa [← fixed_set_eq W c r] at r

end

/-! ## One more atom -/

mutual
/-- A flat value that mentions only the first `k` atoms. -/
def Sh.holds (k : Nat) : Sh → V → Bool
  | .bool, _ | .range .., _ => true
  | .atom, v => match v with | .con j _ => Nat.blt j k | _ => false
  | .data rows, v => match v with | .con t vs => Sh.holdsAt k rows t vs | _ => false
  | _, _ => false
def Sh.holdsAt (k : Nat) : List (List Sh) → Nat → List V → Bool
  | [], _, _ => false
  | r :: _, 0, vs => Sh.holdsAll k r vs
  | _ :: rs, t + 1, vs => Sh.holdsAt k rs t vs
def Sh.holdsAll (k : Nat) : List Sh → List V → Bool
  | s :: ss, v :: vs => Sh.holds k s v && Sh.holdsAll k ss vs
  | _, _ => true
end

/-- Replace the value of each entry by one that `f` offers for it. -/
def entries (f : V → List V) : List V → List (List V)
  | .con 0 [a, w] :: es => let r := entries f es; (f w).flatMap fun w => r.map (pairOf a w :: ·)
  | _ :: _ => []
  | [] => [[]]

mutual
/-- What a view on `k` atoms can be if one more atom is kept, the last in order. -/
def ext (k : Nat) : Sh → V → List V
  | .bool, w | .range .., w | .atom, w => [w]
  | .data rows, w => match w with | .con t ws => (extAt k rows t ws).map (.con t) | _ => []
  | .set s, w => if s.whole then [w] else match w with
    | .list ys => let old := ys.filter (s.holds k); (subs ((values (k + 1) s).filter (!s.holds k ·))).map fun new => .list (setView s (old ++ new))
    | _ => []
  | .covered _, _ | .ordered .., _ => []
  | .keyed _ s, w => match w with
    | .list es => (entries (ext k s) es).map .list
    | _ => []
  | .table s, w => match w with
    | .list es => let last := values (k + 1) s
      (entries (ext k s) es).flatMap fun es => last.map fun w => .list (es ++ [pairOf (atomV k) w])
    | _ => []
def extAt (k : Nat) : List (List Sh) → Nat → List V → List (List V)
  | [], _, _ => []
  | r :: _, 0, ws => extAll k r ws
  | _ :: rs, t + 1, ws => extAt k rs t ws
def extAll (k : Nat) : List Sh → List V → List (List V)
  | s :: ss, w :: ws => let r := extAll k ss ws; (ext k s w).flatMap fun w => r.map (w :: ·)
  | _, _ => [[]]
end

mutual
theorem holds_rel {N js i} : ∀ {s : Sh} {x y}, Rel N (js ++ [i]) s x y → s.holds js.length y = true → Rel N js s x y
  | .bool, _, _, h, _ | .range .., _, _, h, _ => h
  | .atom, _, _, h, b => by
    obtain ⟨j, i', e, rfl, rfl⟩ := h
    have b : j < js.length := Nat.blt_eq.mp b
    exact ⟨j, i', by rwa [List.getElem?_append_left b] at e, rfl, rfl⟩
  | .data rows, _, _, h, b => by
    obtain ⟨t, vs, ws, rfl, rfl, h⟩ := h
    exact ⟨t, vs, ws, rfl, rfl, holdsAt_rel h b⟩
  | .set _, _, _, _, b => by cases b
  | .ordered .., _, _, _, b => by cases b
  | .covered _, _, _, _, b => by cases b
  | .table _, _, _, _, b => by cases b
  | .keyed _ _, _, _, _, b => by cases b
theorem holdsAt_rel {N js i} : ∀ {rs : List (List Sh)} {t vs ws}, RelAt N (js ++ [i]) rs t vs ws →
    Sh.holdsAt js.length rs t ws = true → RelAt N js rs t vs ws
  | [], _, _, _, h, _ => h.elim
  | r :: _, 0, _, _, h, b => holdsAll_rel (ss := r) h b
  | _ :: rs, t + 1, _, _, h, b => holdsAt_rel (rs := rs) (t := t) h b
theorem holdsAll_rel {N js i} : ∀ {ss : List Sh} {vs ws}, RelAll N (js ++ [i]) ss vs ws → Sh.holdsAll js.length ss ws = true →
    RelAll N js ss vs ws
  | [], _, _, h, _ => h
  | s :: ss, _, _, h, b => by
    obtain ⟨v, w, vs, ws, rfl, rfl, a, c⟩ := h
    have b := Bool.and_eq_true_iff.mp b
    exact ⟨v, w, vs, ws, rfl, rfl, holds_rel (s := s) a b.1, holdsAll_rel (ss := ss) c b.2⟩
end

theorem mem_entries {f : V → List V} {g h : Nat → V} : ∀ {js : List Nat}, (∀ j ∈ js, g j ∈ f (h j)) →
    js.map (fun j => pairOf (atomV j) (g j)) ∈ entries f (js.map fun j => pairOf (atomV j) (h j))
  | [], _ => by simp [entries]
  | j :: js, k => by
    simp only [List.map_cons, pairOf, entries, List.mem_flatMap, List.mem_map]
    exact ⟨g j, k j (by simp), _, mem_entries fun j m => k j (List.mem_cons_of_mem _ m), rfl⟩

private theorem valid_ext {k s ys} (h : ValidSet k s ys) (p : V → Bool)
    (added : ∀ y, p y = true → Member (k + 1) s y) :
    ValidSet (k + 1) s (setView s (ys.filter (s.holds k) ++ ((values (k + 1) s).filter (!s.holds k ·)).filter p)) := by
  refine ⟨?_, ?_, ordered_setView⟩
  case refine_2 =>
    intro v m
    rw [mem_setView] at m
    rcases List.mem_append.mp m with old | new
    · obtain ⟨f, fits⟩ := h.2 _ (List.mem_filter.mp old).1
      exact ⟨f, fun n le => fits n (Nat.le_trans (Nat.le_succ _) le)⟩
    · exact added _ (List.mem_filter.mp new).2
  rintro rfl
  simp only [setView, Sh.whole, Bool.false_eq_true, ite_false]
  obtain ⟨old, ho⟩ := h.1 rfl
  obtain ⟨new, hn⟩ := atom_filter (k + 1) (!Sh.holds k .atom ·)
  constructor
  · refine ascending_iff_pairwise.mpr (List.pairwise_append.mpr
      ⟨ascending_iff_pairwise.mp (ascending_filter _ old), ascending_iff_pairwise.mp (ascending_filter _ new), ?_⟩)
    intro x hx y hy
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp (ho x (List.mem_filter.mp hx).1)
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp (hn y (List.mem_filter.mp hy).1)
    have yes : i < k := Nat.blt_eq.mp (List.mem_filter.mp hx).2
    have no : (!Nat.blt j k) = true := (List.mem_filter.mp (List.mem_filter.mp hy).1).2
    have notOld : ¬j < k := by
      intro lt
      rw [Nat.blt_eq.mpr lt] at no
      cases no
    exact (Elems.order i j).trans (ncmp_lt.mpr (by omega))
  · intro v m
    rcases List.mem_append.mp m with h | h
    · have := ho v (List.mem_filter.mp h).1
      rw [atoms, List.range_succ, List.map_append]
      exact List.mem_append_left _ this
    · exact hn v (List.mem_filter.mp h).1

mutual
theorem ext_view {N js i} (W : Win N (js ++ [i])) : ∀ {s : Sh} {v u}, s.whole = true → Fits N s v → Rel N js s v u →
    ∃ w, w ∈ ext js.length s u ∧ Rel N (js ++ [i]) s v w
  | .bool, _, u, _, _, h | .range .., _, u, _, _, h => ⟨u, by simp [ext], h⟩
  | .atom, _, _, o, _, _ => by cases o
  | .data rows, _, _, o, fits, h => by
    obtain ⟨t, vs, ws, rfl, rfl, h⟩ := h
    obtain ⟨t', _, _, e, e', fits⟩ := fits
    cases e
    cases e'
    obtain ⟨us, m, r⟩ := extAt_view W o fits h
    exact ⟨.con t us, by simp only [ext, List.mem_map]; exact ⟨us, m, rfl⟩, t, vs, us, rfl, rfl, r⟩
  | .set s, _, _, o, fits, h => by
    by_cases c : s.whole = true
    · have prev : Win N js :=
        ⟨fun i m => W.small i (List.mem_append_left _ m), (List.pairwise_append.mp W.rising).1⟩
      rw [← fixed_set_eq prev c h]
      exact ⟨_, by simp [ext, c], fixed_set_view W c o fits⟩
    obtain ⟨xs, ys, rfl, rfl, vx, vy, h⟩ := h
    classical
    refine ⟨.list (setView s (ys.filter (s.holds js.length) ++ ((values (js.length + 1) s).filter (!s.holds js.length ·)).filter
      fun y => decide (∃ x ∈ xs, Rel N (js ++ [i]) s x y))), ?_, xs, _, rfl, rfl, vx, ?_, fun x y r => ?_⟩
    · simp only [ext, ite_eq_right c, List.mem_map]
      exact ⟨_, filter_subs _ _, rfl⟩
    · rw [List.length_append, List.length_singleton]
      refine valid_ext vy _ fun y e => ?_
      obtain ⟨x, _, rel⟩ := of_decide_eq_true e
      simpa only [List.length_append, List.length_singleton] using (member_view W o rel).2
    · have old := fun b => h x y (holds_rel r b)
      have val := rel_values o r
      rw [List.length_append] at val
      simp only [mem_setView, List.mem_append, List.mem_filter, decide_eq_true_eq, Bool.not_eq_true']
      constructor
      · intro m
        cases b : s.holds js.length y
        · exact .inr ⟨⟨val, rfl⟩, x, m, r⟩
        · exact .inl ⟨(old b).mp m, rfl⟩
      · rintro (⟨m, b⟩ | ⟨_, x', m, r'⟩)
        · exact (old b).mpr m
        · exact (rel_eq W o r r').mpr rfl ▸ m
  | .ordered .., _, _, o, _, _ => by cases o
  | .covered _, _, _, o, _, _ => by cases o
  | .keyed m s, _, _, o, fits, h => by
    obtain ⟨f, g, rfl, rfl, h⟩ := h
    obtain ⟨f', g', e1, e2, fits⟩ := fits
    have pick : ∀ j, ∃ w, j < m → w ∈ ext js.length s (g j) ∧ Rel N (js ++ [i]) s (f j) w := by
      intro j
      by_cases hj : j < m
      · have r := fits j hj
        rw [← tab_inj (V.list.inj e1) j hj, ← tab_inj (V.list.inj e2) j hj] at r
        obtain ⟨w, hw⟩ := ext_view W (s := s) o r (h j hj)
        exact ⟨w, fun _ => hw⟩
      · exact ⟨.bool false, fun h => absurd h hj⟩
    obtain ⟨c, hc⟩ := Classical.axiomOfChoice pick
    refine ⟨.list (tab m c), ?_, f, c, rfl, rfl, fun j hj => (hc j hj).2⟩
    simp only [ext, List.mem_map]
    exact ⟨_, mem_entries fun j hj => (hc j (List.mem_range.mp hj)).1, rfl⟩
  | .table s, _, _, o, fits, h => by
    obtain ⟨f, g, rfl, rfl, h⟩ := h
    obtain ⟨f', g', e1, e2, fits⟩ := fits
    simp only [V.list.injEq] at e1
    simp only [List.length_range, V.list.injEq] at e2
    have own : ∀ i, i < N → Fits N s (f i) := fun i hi => by
      have := fits i i (List.getElem?_range hi)
      rwa [← tab_inj e1 i hi, ← tab_inj e2 i hi] at this
    have pick : ∀ j : Nat, ∃ w : V, (∀ i' : Nat, js[j]? = some i' → w ∈ ext js.length s (g j) ∧ Rel N (js ++ [i]) s (f i') w) ∧
        (j = js.length → w ∈ values (js.length + 1) s ∧ Rel N (js ++ [i]) s (f i) w) := fun j => by
      cases k : js[j]? with
      | none =>
        obtain ⟨w, hw⟩ := view W (s := s) o (own i (W.small i (by simp)))
        rw [List.length_append] at hw
        exact ⟨w, fun i' e => (by cases e), fun _ => hw⟩
      | some i' =>
        obtain ⟨w, hw⟩ := ext_view W (s := s) o (own i' (W.small i' (List.mem_append_left _ (List.mem_of_getElem? k)))) (h j i' k)
        refine ⟨w, fun i'' e => (by cases e; exact hw), fun e => ?_⟩
        subst e
        have := (List.getElem?_eq_some_iff.mp k).1
        omega
    obtain ⟨c, hc⟩ := Classical.axiomOfChoice pick
    refine ⟨.list (tab (js ++ [i]).length c), ?_, f, c, rfl, rfl, fun j i' e => ?_⟩
    · simp only [ext, List.mem_flatMap, List.mem_map]
      refine ⟨tab js.length c, mem_entries fun j m => ?_, c js.length, ((hc _).2 rfl).1, ?_⟩
      · have hj := List.mem_range.mp m
        exact ((hc j).1 js[j] (List.getElem?_eq_getElem hj)).1
      · rw [List.length_append, List.length_singleton, tab, tab, List.range_succ, List.map_append]
        rfl
    · by_cases hj : j < js.length
      · rw [List.getElem?_append_left hj] at e
        exact ((hc j).1 i' e).2
      · have len := (List.getElem?_eq_some_iff.mp e).1
        rw [List.length_append, List.length_singleton] at len
        have : j = js.length := by omega
        subst this
        rw [List.getElem?_concat_length] at e
        cases e
        exact ((hc _).2 rfl).2
theorem extAt_view {N js i} (W : Win N (js ++ [i])) : ∀ {rs : List (List Sh)} {t vs us}, Sh.wholeRows rs = true →
    RelAt N (List.range N) rs t vs vs → RelAt N js rs t vs us → ∃ ws, ws ∈ extAt js.length rs t us ∧ RelAt N (js ++ [i]) rs t vs ws
  | [], _, _, _, _, _, h => h.elim
  | r :: _, 0, _, _, o, fits, h => extAll_view W (ss := r) (Bool.and_eq_true_iff.mp o).1 fits h
  | _ :: rs, t + 1, _, _, o, fits, h => extAt_view W (rs := rs) (t := t) (Bool.and_eq_true_iff.mp o).2 fits h
theorem extAll_view {N js i} (W : Win N (js ++ [i])) : ∀ {ss : List Sh} {vs us}, Sh.wholeAll ss = true →
    RelAll N (List.range N) ss vs vs → RelAll N js ss vs us → ∃ ws, ws ∈ extAll js.length ss us ∧ RelAll N (js ++ [i]) ss vs ws
  | [], _, _, _, _, h => ⟨[], by simp [extAll], h.1, rfl⟩
  | s :: ss, _, _, o, fits, h => by
    obtain ⟨v, u, vs, us, rfl, rfl, a, b⟩ := h
    obtain ⟨_, _, _, _, e, e', fa, fb⟩ := fits
    cases e
    cases e'
    have o := Bool.and_eq_true_iff.mp o
    obtain ⟨w, m, r⟩ := ext_view W (s := s) o.1 fa a
    obtain ⟨ws, m', r'⟩ := extAll_view W (ss := ss) o.2 fb b
    refine ⟨w :: ws, ?_, v, w, vs, ws, rfl, rfl, r, r'⟩
    simp only [extAll, List.mem_flatMap, List.mem_map]
    exact ⟨w, m, ws, m', rfl⟩
end

end F0.V11.Family
