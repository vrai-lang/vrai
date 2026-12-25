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

/-- The shape of a value: `atom` is an element of the type that varies, `data` has the arguments of each constructor,
and `table` is a map from all atoms. -/
inductive Sh where
  | bool
  | atom
  | data (rows : List (List Sh))
  | set (s : Sh)
  | table (s : Sh)

mutual
def Sh.same : Sh → Sh → Bool
  | .bool, .bool | .atom, .atom => true
  | .data a, .data b => Sh.sameRows a b
  | .set a, .set b | .table a, .table b => Sh.same a b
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

def atomV (i : Nat) : V := .con i []

/-- The map with the entry `f i` for each of `n` atoms. -/
def tab (n : Nat) (f : Nat → V) : List V := (List.range n).map fun i => pairOf (atomV i) (f i)

/-! ## The view -/

mutual
def Rel (N : Nat) (is : List Nat) : Sh → V → V → Prop
  | .bool, v, w => ∃ b, v = .bool b ∧ w = .bool b
  | .atom, v, w => ∃ j i, is[j]? = some i ∧ v = atomV i ∧ w = atomV j
  | .data rows, v, w => ∃ t vs ws, v = .con t vs ∧ w = .con t ws ∧ RelAt N is rows t vs ws
  | .set s, v, w => ∃ xs ys, v = .list xs ∧ w = .list ys ∧ ∀ x y, Rel N is s x y → (x ∈ xs ↔ y ∈ ys)
  | .table s, v, w => ∃ f g, v = .list (tab N f) ∧ w = .list (tab is.length g) ∧
      ∀ j i, is[j]? = some i → Rel N is s (f i) (g j)
def RelAt (N : Nat) (is : List Nat) : List (List Sh) → Nat → List V → List V → Prop
  | [], _, _, _ => False
  | r :: _, 0, vs, ws => RelAll N is r vs ws
  | _ :: rs, t + 1, vs, ws => RelAt N is rs t vs ws
def RelAll (N : Nat) (is : List Nat) : List Sh → List V → List V → Prop
  | [], vs, ws => vs = [] ∧ ws = []
  | s :: ss, vs, ws => ∃ v w vs' ws', vs = v :: vs' ∧ ws = w :: ws' ∧ Rel N is s v w ∧ RelAll N is ss vs' ws'
end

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

theorem atomV_inj {i j} : atomV i = atomV j ↔ i = j := by simp [atomV]

mutual
/-- No map and no set inside: a kept value and its view determine each other. -/
def Sh.flat : Sh → Bool
  | .bool | .atom => true
  | .data rows => Sh.flatRows rows
  | _ => false
def Sh.flatRows : List (List Sh) → Bool
  | [] => true
  | r :: rs => Sh.flatAll r && Sh.flatRows rs
def Sh.flatAll : List Sh → Bool
  | [] => true
  | s :: ss => s.flat && Sh.flatAll ss
end

mutual
theorem rel_eq {N is} (W : Win N is) : ∀ {s : Sh} {x y x' y'}, s.flat = true → Rel N is s x y → Rel N is s x' y' →
    (x = x' ↔ y = y')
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
  | .table _, _, _, _, _, f, _, _ => by cases f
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
/-- A value of this shape that mentions no atom, so that it is its own view. A set must be of a flat shape. -/
def Sh.still : Sh → V → Bool
  | .bool, v => match v with | .bool _ => true | _ => false
  | .data rows, v => match v with | .con t vs => Sh.stillAt rows t vs | _ => false
  | .set s, v => match v with | .list xs => s.flat && xs.all (Sh.still s) | _ => false
  | _, _ => false
def Sh.stillAt : List (List Sh) → Nat → List V → Bool
  | [], _, _ => false
  | r :: _, 0, vs => Sh.stillAll r vs
  | _ :: rs, t + 1, vs => Sh.stillAt rs t vs
def Sh.stillAll : List Sh → List V → Bool
  | [], vs => vs.isEmpty
  | s :: ss, vs => match vs with | v :: vs => Sh.still s v && Sh.stillAll ss vs | [] => false
end

mutual
theorem still_rel {N is} (W : Win N is) : ∀ {s : Sh} {v}, s.still v = true → Rel N is s v v
  | .bool, v, h => by
    cases v <;> first | exact ⟨_, rfl, rfl⟩ | cases h
  | .atom, _, h => by cases h
  | .data rows, v, h => by
    cases v <;> first | exact ⟨_, _, _, rfl, rfl, stillAt_rel W h⟩ | cases h
  | .set s, v, h => by
    cases v <;> try cases h
    rename_i xs
    have h := Bool.and_eq_true_iff.mp h
    refine ⟨xs, xs, rfl, rfl, fun x y r => ?_⟩
    constructor
    · intro m
      exact (rel_eq W h.1 (still_rel W (s := s) (List.all_eq_true.mp h.2 x m)) r).mp rfl ▸ m
    · intro m
      exact (rel_eq W h.1 (still_rel W (s := s) (List.all_eq_true.mp h.2 y m)) r).mpr rfl ▸ m
  | .table _, _, h => by cases h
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

mutual
/-- A value of this shape has a view whatever atoms are kept: single atoms occur in it only inside a set. -/
def Sh.whole : Sh → Bool
  | .bool => true
  | .atom => false
  | .data rows => Sh.wholeRows rows
  | .set s => s.flat
  | .table s => s.whole
def Sh.wholeRows : List (List Sh) → Bool
  | [] => true
  | r :: rs => Sh.wholeAll r && Sh.wholeRows rs
def Sh.wholeAll : List Sh → Bool
  | [] => true
  | s :: ss => s.whole && Sh.wholeAll ss
end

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

mutual
/-- The values of a shape with `k` atoms. -/
def values (k : Nat) : Sh → List V
  | .bool => [.bool false, .bool true]
  | .atom => atoms k
  | .data rows => valuesAt k 0 rows
  | .set s => (subs (values k s)).map .list
  | .table s => (tabs (values k s) 0 k).map .list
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
  | .table _, _, _, f, _ => by cases f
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

/-- A value has the shape if it is its own view when every atom is kept. -/
abbrev Fits (N : Nat) (s : Sh) (v : V) : Prop := Rel N (List.range N) s v v

theorem tab_inj {n f g} (h : tab n f = tab n g) : ∀ i, i < n → f i = g i := by
  intro i hi
  have := congrArg (·[i]?) h
  simpa [tab, List.getElem?_map, List.getElem?_range hi, pairOf] using this

mutual
theorem view {N is} (W : Win N is) : ∀ {s : Sh} {v}, s.whole = true → Fits N s v →
    ∃ w, w ∈ values is.length s ∧ Rel N is s v w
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
    obtain ⟨xs, _, rfl, _, _⟩ := h
    classical
    refine ⟨.list ((values is.length s).filter fun y => decide (∃ x ∈ xs, Rel N is s x y)), ?_, xs, _, rfl, rfl, ?_⟩
    · simp only [values, List.mem_map]
      exact ⟨_, filter_subs _ _, rfl⟩
    · intro x y r
      simp only [List.mem_filter, decide_eq_true_eq]
      constructor
      · exact fun m => ⟨rel_values o r, x, m, r⟩
      · rintro ⟨_, x', m, r'⟩
        exact (rel_eq W o r r').mpr rfl ▸ m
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

end F0.V11.Family
