import V11Orbit

/-!
# Laws of renaming

On values that fit a shape, renaming is a group action: the identity does nothing (`ren_id`), two
renamings compose (`ren_comp`), and each keeps the shape (`fits_ren`). `mem_perms` says that `perms`
lists every permutation.
-/

namespace F0.V11

/-! ## Ascending lists -/

theorem ascending_rising : ∀ {xs}, Ascending xs → rising xs = true
  | [], _ => rfl
  | [_], _ => rfl
  | v :: w :: vs, h => by
    simp only [rising, h.1 w (by simp), ascending_rising h.2, Bool.and_self]

theorem rising_iff {xs} : rising xs = true ↔ Ascending xs := ⟨rising_ascending, ascending_rising⟩

theorem toSet_self {xs} (h : Ascending xs) : toSet xs = xs :=
  ascending_ext (toSet_ascending _) h fun _ => mem_toSet

theorem toSet_map_toSet (f : V → V) (xs : List V) : toSet ((toSet xs).map f) = toSet (xs.map f) :=
  toSet_eq_iff.mpr fun v => by simp only [List.mem_map, mem_toSet]

theorem ascending_nodup {xs} (h : Ascending xs) : xs.Nodup := rising_nodup (ascending_rising h)

theorem cmp_irrefl {v : V} : V.cmp v v ≠ .lt := by rw [cmp_refl]; nofun

theorem length_insert {v : V} : ∀ {xs}, v ∉ xs → (insert v xs).length = xs.length + 1
  | [], _ => rfl
  | w :: ws, h => by
    unfold insert
    split
    · rfl
    · rename_i e; exact absurd (cmp_eq.mp e ▸ List.mem_cons_self) h
    · simp [length_insert (v := v) (xs := ws) (fun m => h (List.mem_cons_of_mem _ m))]

theorem length_toSet : ∀ {xs : List V}, xs.Nodup → (toSet xs).length = xs.length
  | [], _ => rfl
  | v :: vs, h => by
    have k := List.nodup_cons.mp h
    simp only [toSet, List.length_cons, length_insert (fun m => k.1 (mem_toSet.mp m)), length_toSet k.2]

/-! ## Tables -/

/-- A list of pairs with at most one value for each key. -/
structure Table (ps : List V) : Prop where
  pairs : ∀ p ∈ ps, ∃ a b, p = pairOf a b
  single : ∀ a b b', pairOf a b ∈ ps → pairOf a b' ∈ ps → b = b'

theorem mem_keysOf {k : V} {ps} (h : ∀ p ∈ ps, ∃ a b, p = pairOf a b) :
    k ∈ keysOf ps ↔ ∃ b, pairOf k b ∈ ps := by
  simp only [keysOf, List.mem_filterMap]
  constructor
  · rintro ⟨p, m, e⟩
    obtain ⟨a, b, rfl⟩ := h p m
    simp only [pairOf, Option.some.injEq] at e
    exact ⟨b, e ▸ m⟩
  · rintro ⟨b, m⟩
    exact ⟨_, m, rfl⟩

theorem cmp_pair {a b c d : V} : V.cmp (pairOf a b) (pairOf c d) = (V.cmp a c).then (V.cmp b d) := by
  have : ncmp 0 0 = .eq := ncmp_eq.mpr rfl
  simp only [pairOf, V.cmp, cmpAll, this]
  cases V.cmp a c <;> cases V.cmp b d <;> rfl

/-- The keys of a table in ascending order are ascending, and only then. -/
theorem keys_ascending : ∀ {ps}, (∀ p ∈ ps, ∃ a b, p = pairOf a b) →
    (Ascending (keysOf ps) ↔ Ascending ps ∧ Table ps)
  | [], _ => by simp [keysOf, Ascending]; exact ⟨by simp, by simp⟩
  | p :: ps, h => by
    obtain ⟨a, b, rfl⟩ := h p (by simp)
    have rest : ∀ p ∈ ps, ∃ a b, p = pairOf a b := fun p m => h p (List.mem_cons_of_mem _ m)
    have ih := keys_ascending rest
    have head : keysOf (pairOf a b :: ps) = a :: keysOf ps := rfl
    rw [head]
    constructor
    · rintro ⟨low, up⟩
      obtain ⟨asc, tab⟩ := ih.mp up
      have less : ∀ c d, pairOf c d ∈ ps → V.cmp a c = .lt := fun c d m =>
        low c ((mem_keysOf rest).mpr ⟨d, m⟩)
      refine ⟨⟨fun q m => ?_, asc⟩, h, fun c d d' m m' => ?_⟩
      · obtain ⟨c, d, rfl⟩ := rest q m
        rw [cmp_pair, less c d m]; rfl
      · rcases List.mem_cons.mp m with e | m <;> rcases List.mem_cons.mp m' with e' | m'
        · simp only [pairOf, V.con.injEq, List.cons.injEq, true_and, and_true] at e e'
          rw [e.2, e'.2]
        · simp only [pairOf, V.con.injEq, List.cons.injEq, true_and, and_true] at e
          exact absurd (e.1 ▸ less c d' m') cmp_irrefl
        · simp only [pairOf, V.con.injEq, List.cons.injEq, true_and, and_true] at e'
          exact absurd (e'.1 ▸ less c d m) cmp_irrefl
        · exact tab.single c d d' m m'
    · rintro ⟨⟨low, asc⟩, tab⟩
      refine ⟨fun c m => ?_, ih.mpr ⟨asc, rest, fun c d d' m m' =>
        tab.single c d d' (List.mem_cons_of_mem _ m) (List.mem_cons_of_mem _ m')⟩⟩
      obtain ⟨d, m⟩ := (mem_keysOf rest).mp m
      have := low _ m
      rw [cmp_pair, then_lt] at this
      rcases this with l | ⟨e, l⟩
      · exact l
      · have e := cmp_eq.mp e
        subst e
        have := tab.single a b d (by simp) (List.mem_cons_of_mem _ m)
        subst this
        exact absurd l cmp_irrefl

theorem entryFits_iff {f g : V → Bool} {p} :
    entryFits f g p = true ↔ ∃ a b, p = pairOf a b ∧ f a = true ∧ g b = true := by
  constructor
  · intro h
    unfold entryFits at h
    split at h
    · exact ⟨_, _, rfl, by simpa using h⟩
    · cases h
  · rintro ⟨a, b, rfl, fa, gb⟩
    simp [entryFits, pairOf, fa, gb]

theorem entryWith_pair {f g : V → V} {a b} : entryWith f g (pairOf a b) = pairOf (f a) (g b) := rfl

theorem fits_set {n s v} : Shape.fits n (.set s) v = true ↔
    ∃ xs, v = .list xs ∧ Ascending xs ∧ ∀ x ∈ xs, s.fits n x = true := by
  cases v <;> simp [Shape.fits, rising_iff]

theorem fits_seq {n s v} : Shape.fits n (.seq s) v = true ↔
    ∃ xs, v = .list xs ∧ ∀ x ∈ xs, s.fits n x = true := by
  cases v <;> simp [Shape.fits]

theorem fits_map {n k s v} : Shape.fits n (.map k s) v = true ↔
    ∃ ps, v = .list ps ∧ Ascending ps ∧ Table ps ∧
      ∀ a b, pairOf a b ∈ ps → k.fits n a = true ∧ s.fits n b = true := by
  cases v <;> simp only [Shape.fits, Bool.false_eq_true, reduceCtorEq, false_and, exists_false,
    Bool.and_eq_true, List.all_eq_true, entryFits_iff, rising_iff, V.list.injEq, exists_eq_left']
  rename_i ps
  constructor
  · rintro ⟨up, all⟩
    have pairs : ∀ p ∈ ps, ∃ a b, p = pairOf a b := fun p m =>
      let ⟨a, b, e, _⟩ := all p m; ⟨a, b, e⟩
    obtain ⟨asc, tab⟩ := (keys_ascending pairs).mp up
    refine ⟨asc, tab, fun a b m => ?_⟩
    obtain ⟨c, d, e, h⟩ := all _ m
    simp only [pairOf, V.con.injEq, List.cons.injEq, true_and, and_true] at e
    rw [e.1, e.2]
    exact h
  · rintro ⟨asc, tab, all⟩
    refine ⟨(keys_ascending tab.pairs).mpr ⟨asc, tab⟩, fun p m => ?_⟩
    obtain ⟨a, b, rfl⟩ := tab.pairs p m
    exact ⟨a, b, rfl, all a b m⟩

theorem fits_con {n rows v} : Shape.fits n (.con rows) v = true ↔
    ∃ i vs, v = .con i vs ∧ fitsRow n rows i vs = true := by
  cases v with
  | con i vs => exact ⟨fun h => ⟨i, vs, rfl, h⟩, by rintro ⟨_, _, e, h⟩; cases e; exact h⟩
  | _ => simp [Shape.fits]

theorem fits_atom {n v} : Shape.fits n .atom v = true ↔ ∃ i, v = .con i [] ∧ i < n := by
  cases v with
  | con i vs => cases vs <;> simp [Shape.fits, Nat.ble_eq, Nat.succ_le_iff]
  | _ => simp [Shape.fits]

theorem ren_plain {f v} : Shape.ren f .plain v = v := by cases v <;> rfl

theorem fits_plain {n v} : Shape.fits n .plain v = true := by cases v <;> rfl

/-! ## The identity -/

mutual
theorem ren_same {n f h} (e : ∀ i, i < n → f i = h i) : ∀ (s : Shape) (v : V), s.fits n v = true →
    s.ren f v = s.ren h v
  | .plain, v, _ => by rw [ren_plain, ren_plain]
  | .atom, v, k => by
    obtain ⟨i, rfl, l⟩ := fits_atom.mp k
    simp only [Shape.ren, e i l]
  | .con rows, v, k => by
    obtain ⟨i, vs, rfl, w⟩ := fits_con.mp k
    simp only [Shape.ren, renRow_same e rows i vs w]
  | .seq s, v, k => by
    obtain ⟨xs, rfl, w⟩ := fits_seq.mp k
    simp only [Shape.ren, V.list.injEq]
    exact List.map_congr_left fun x m => ren_same e s x (w x m)
  | .set s, v, k => by
    obtain ⟨xs, rfl, _, w⟩ := fits_set.mp k
    simp only [Shape.ren, V.list.injEq]
    exact congrArg toSet (List.map_congr_left fun x m => ren_same e s x (w x m))
  | .map a b, v, k => by
    obtain ⟨ps, rfl, _, t, w⟩ := fits_map.mp k
    simp only [Shape.ren, V.list.injEq]
    refine congrArg toSet (List.map_congr_left fun p m => ?_)
    obtain ⟨x, y, rfl⟩ := t.pairs p m
    rw [entryWith_pair, entryWith_pair, ren_same e a x (w x y m).1, ren_same e b y (w x y m).2]
theorem renRow_same {n f h} (e : ∀ i, i < n → f i = h i) : ∀ (rs : List (List Shape)) (i : Nat)
    (vs : List V), fitsRow n rs i vs = true → renRow f rs i vs = renRow h rs i vs
  | [], _, _, k => by cases k
  | r :: _, 0, vs, k => renArgs_same e r vs k
  | _ :: rs, i + 1, vs, k => renRow_same e rs i vs k
theorem renArgs_same {n f h} (e : ∀ i, i < n → f i = h i) : ∀ (ss : List Shape) (vs : List V),
    fitsArgs n ss vs = true → renArgs f ss vs = renArgs h ss vs
  | [], [], _ => rfl
  | [], _ :: _, k => by cases k
  | _ :: _, [], k => by cases k
  | s :: ss, v :: vs, k => by
    simp only [fitsArgs, Bool.and_eq_true] at k
    simp only [renArgs, ren_same e s v k.1, renArgs_same e ss vs k.2]
end

mutual
theorem ren_id {n} : ∀ (s : Shape) (v : V), s.fits n v = true → s.ren id v = v
  | .plain, v, _ => ren_plain
  | .atom, v, k => by
    obtain ⟨i, rfl, l⟩ := fits_atom.mp k
    rfl
  | .con rows, v, k => by
    obtain ⟨i, vs, rfl, w⟩ := fits_con.mp k
    simp only [Shape.ren, renRow_id rows i vs w]
  | .seq s, v, k => by
    obtain ⟨xs, rfl, w⟩ := fits_seq.mp k
    simp only [Shape.ren, V.list.injEq]
    exact (List.map_congr_left fun x m => ren_id s x (w x m)).trans (List.map_id' xs)
  | .set s, v, k => by
    obtain ⟨xs, rfl, up, w⟩ := fits_set.mp k
    simp only [Shape.ren, V.list.injEq]
    rw [(List.map_congr_left fun x m => ren_id s x (w x m)).trans (List.map_id' xs), toSet_self up]
  | .map a b, v, k => by
    obtain ⟨ps, rfl, up, t, w⟩ := fits_map.mp k
    simp only [Shape.ren, V.list.injEq]
    have : ps.map (entryWith (Shape.ren id a) (Shape.ren id b)) = ps := by
      refine (List.map_congr_left fun p m => ?_).trans (List.map_id' ps)
      obtain ⟨x, y, rfl⟩ := t.pairs p m
      rw [entryWith_pair, ren_id a x (w x y m).1, ren_id b y (w x y m).2]
    rw [this, toSet_self up]
theorem renRow_id {n} : ∀ (rs : List (List Shape)) (i : Nat) (vs : List V),
    fitsRow n rs i vs = true → renRow id rs i vs = vs
  | [], _, _, k => by cases k
  | r :: _, 0, vs, k => renArgs_id r vs k
  | _ :: rs, i + 1, vs, k => renRow_id rs i vs k
theorem renArgs_id {n} : ∀ (ss : List Shape) (vs : List V),
    fitsArgs n ss vs = true → renArgs id ss vs = vs
  | [], [], _ => rfl
  | [], _ :: _, k => by cases k
  | _ :: _, [], k => by cases k
  | s :: ss, v :: vs, k => by
    simp only [fitsArgs, Bool.and_eq_true] at k
    simp only [renArgs, ren_id s v k.1, renArgs_id ss vs k.2]
end

/-! ## Composition -/

mutual
theorem ren_comp {n} (f g : Nat → Nat) : ∀ (s : Shape) (v : V), s.fits n v = true →
    s.ren f (s.ren g v) = s.ren (f ∘ g) v
  | .plain, v, _ => by rw [ren_plain, ren_plain, ren_plain]
  | .atom, v, k => by
    obtain ⟨i, rfl, l⟩ := fits_atom.mp k
    rfl
  | .con rows, v, k => by
    obtain ⟨i, vs, rfl, w⟩ := fits_con.mp k
    simp only [Shape.ren, renRow_comp f g rows i vs w]
  | .seq s, v, k => by
    obtain ⟨xs, rfl, w⟩ := fits_seq.mp k
    simp only [Shape.ren, V.list.injEq, List.map_map]
    exact List.map_congr_left fun x m => ren_comp f g s x (w x m)
  | .set s, v, k => by
    obtain ⟨xs, rfl, _, w⟩ := fits_set.mp k
    simp only [Shape.ren, V.list.injEq, toSet_map_toSet, List.map_map]
    exact congrArg toSet (List.map_congr_left fun x m => ren_comp f g s x (w x m))
  | .map a b, v, k => by
    obtain ⟨ps, rfl, _, t, w⟩ := fits_map.mp k
    simp only [Shape.ren, V.list.injEq, toSet_map_toSet, List.map_map]
    refine congrArg toSet (List.map_congr_left fun p m => ?_)
    obtain ⟨x, y, rfl⟩ := t.pairs p m
    change pairOf (a.ren f (a.ren g x)) (b.ren f (b.ren g y)) = pairOf _ _
    rw [ren_comp f g a x (w x y m).1, ren_comp f g b y (w x y m).2]
theorem renRow_comp {n} (f g : Nat → Nat) : ∀ (rs : List (List Shape)) (i : Nat) (vs : List V),
    fitsRow n rs i vs = true → renRow f rs i (renRow g rs i vs) = renRow (f ∘ g) rs i vs
  | [], _, _, k => by cases k
  | r :: _, 0, vs, k => renArgs_comp f g r vs k
  | _ :: rs, i + 1, vs, k => renRow_comp f g rs i vs k
theorem renArgs_comp {n} (f g : Nat → Nat) : ∀ (ss : List Shape) (vs : List V),
    fitsArgs n ss vs = true → renArgs f ss (renArgs g ss vs) = renArgs (f ∘ g) ss vs
  | [], [], _ => rfl
  | [], _ :: _, k => by cases k
  | _ :: _, [], k => by cases k
  | s :: ss, v :: vs, k => by
    simp only [fitsArgs, Bool.and_eq_true] at k
    simp only [renArgs, ren_comp f g s v k.1, renArgs_comp f g ss vs k.2]
end

/-! ## Renamings that can be undone -/

/-- `f` permutes the first `n` numbers, and `g` undoes it. -/
structure Undoes (n : Nat) (f g : Nat → Nat) : Prop where
  into : ∀ i, i < n → f i < n
  back : ∀ i, i < n → g (f i) = i

theorem Undoes.ren {n f g} (u : Undoes n f g) {s : Shape} {v} (h : s.fits n v = true) :
    s.ren g (s.ren f v) = v := by
  rw [ren_comp g f s v h, ren_same (f := g ∘ f) (h := id) (fun i l => u.back i l) s v h, ren_id s v h]

/-- Different values stay different. -/
theorem Undoes.inj {n f g} (u : Undoes n f g) {s : Shape} {v w} (hv : s.fits n v = true)
    (hw : s.fits n w = true) (e : s.ren f v = s.ren f w) : v = w := by
  rw [← u.ren hv, e, u.ren hw]

theorem pair_inj {a b c d : V} : pairOf a b = pairOf c d ↔ a = c ∧ b = d := by
  simp only [pairOf, V.con.injEq, List.cons.injEq, true_and, and_true]

theorem mem_entries {f g : V → V} {ps : List V} {x y} (t : ∀ p ∈ ps, ∃ a b, p = pairOf a b) :
    pairOf x y ∈ ps.map (entryWith f g) ↔ ∃ a b, pairOf a b ∈ ps ∧ f a = x ∧ g b = y := by
  rw [List.mem_map]
  constructor
  · rintro ⟨p, m, e⟩
    obtain ⟨a, b, rfl⟩ := t p m
    exact ⟨a, b, m, pair_inj.mp e⟩
  · rintro ⟨a, b, m, rfl, rfl⟩
    exact ⟨_, m, rfl⟩

theorem entries_pairs {f g : V → V} {ps : List V} (t : ∀ p ∈ ps, ∃ a b, p = pairOf a b) :
    ∀ p ∈ ps.map (entryWith f g), ∃ a b, p = pairOf a b := by
  intro p m
  obtain ⟨q, l, rfl⟩ := List.mem_map.mp m
  obtain ⟨a, b, rfl⟩ := t q l
  exact ⟨_, _, entryWith_pair⟩

mutual
theorem fits_ren {n f g} (u : Undoes n f g) : ∀ (s : Shape) (v : V), s.fits n v = true →
    s.fits n (s.ren f v) = true
  | .plain, v, _ => fits_plain
  | .atom, v, k => by
    obtain ⟨i, rfl, l⟩ := fits_atom.mp k
    exact fits_atom.mpr ⟨f i, rfl, u.into i l⟩
  | .con rows, v, k => by
    obtain ⟨i, vs, rfl, w⟩ := fits_con.mp k
    exact fits_con.mpr ⟨i, _, rfl, fitsRow_ren u rows i vs w⟩
  | .seq s, v, k => by
    obtain ⟨xs, rfl, w⟩ := fits_seq.mp k
    refine fits_seq.mpr ⟨_, rfl, fun x m => ?_⟩
    obtain ⟨y, l, rfl⟩ := List.mem_map.mp m
    exact fits_ren u s y (w y l)
  | .set s, v, k => by
    obtain ⟨xs, rfl, _, w⟩ := fits_set.mp k
    refine fits_set.mpr ⟨_, rfl, toSet_ascending _, fun x m => ?_⟩
    obtain ⟨y, l, rfl⟩ := List.mem_map.mp (mem_toSet.mp m)
    exact fits_ren u s y (w y l)
  | .map a b, v, k => by
    obtain ⟨ps, rfl, _, t, w⟩ := fits_map.mp k
    have pairs := entries_pairs (f := a.ren f) (g := b.ren f) t.pairs
    refine fits_map.mpr ⟨_, rfl, toSet_ascending _, ⟨fun p m => pairs p (mem_toSet.mp m), ?_⟩, ?_⟩
    · intro x y y' m m'
      obtain ⟨c, d, l, rfl, rfl⟩ := (mem_entries t.pairs).mp (mem_toSet.mp m)
      obtain ⟨c', d', l', e, rfl⟩ := (mem_entries t.pairs).mp (mem_toSet.mp m')
      have := u.inj (w _ _ l').1 (w _ _ l).1 e
      subst this
      rw [t.single _ _ _ l l']
    · intro x y m
      obtain ⟨c, d, l, rfl, rfl⟩ := (mem_entries t.pairs).mp (mem_toSet.mp m)
      exact ⟨fits_ren u a c (w c d l).1, fits_ren u b d (w c d l).2⟩
theorem fitsRow_ren {n f g} (u : Undoes n f g) : ∀ (rs : List (List Shape)) (i : Nat) (vs : List V),
    fitsRow n rs i vs = true → fitsRow n rs i (renRow f rs i vs) = true
  | [], _, _, k => by cases k
  | r :: _, 0, vs, k => fitsArgs_ren u r vs k
  | _ :: rs, i + 1, vs, k => fitsRow_ren u rs i vs k
theorem fitsArgs_ren {n f g} (u : Undoes n f g) : ∀ (ss : List Shape) (vs : List V),
    fitsArgs n ss vs = true → fitsArgs n ss (renArgs f ss vs) = true
  | [], [], _ => rfl
  | [], _ :: _, k => by cases k
  | _ :: _, [], k => by cases k
  | s :: ss, v :: vs, k => by
    simp only [fitsArgs, Bool.and_eq_true] at k
    simp only [renArgs, fitsArgs, fits_ren u s v k.1, fitsArgs_ren u ss vs k.2, Bool.and_self]
end

/-! ## Permutations as lists -/

theorem mem_placeO {x : Nat} : ∀ {xs ys : List Nat}, ys ∈ placeO x xs ↔ ∃ a b, xs = a ++ b ∧ ys = a ++ x :: b
  | [], ys => by
    simp only [placeO, List.mem_singleton]
    constructor
    · rintro rfl; exact ⟨[], [], rfl, rfl⟩
    · rintro ⟨a, b, e, rfl⟩
      obtain ⟨rfl, rfl⟩ := List.append_eq_nil_iff.mp e.symm
      rfl
  | y :: xs, ys => by
    simp only [placeO, List.mem_cons, List.mem_map, mem_placeO (xs := xs)]
    constructor
    · rintro (rfl | ⟨_, ⟨a, b, rfl, rfl⟩, rfl⟩)
      · exact ⟨[], _, rfl, rfl⟩
      · exact ⟨y :: a, b, rfl, rfl⟩
    · rintro ⟨a, b, e, rfl⟩
      cases a with
      | nil => cases e; exact .inl rfl
      | cons z a =>
        cases e
        exact .inr ⟨_, ⟨a, b, rfl, rfl⟩, rfl⟩

theorem mem_arrangements : ∀ {xs ys : List Nat}, ys ∈ arrangements xs ↔ ys.Perm xs
  | [], ys => by simp [arrangements]
  | x :: xs, ys => by
    simp only [arrangements, List.mem_flatMap, mem_arrangements (xs := xs), mem_placeO]
    constructor
    · rintro ⟨_, p, a, b, rfl, rfl⟩
      exact List.perm_middle.trans (p.cons x)
    · intro p
      obtain ⟨a, b, rfl⟩ := List.append_of_mem (p.mem_iff.mpr (List.mem_cons_self (a := x)))
      exact ⟨a ++ b, (List.perm_middle.symm.trans p).cons_inv, a, b, rfl, rfl⟩

/-- `perms` lists the permutations, all of them and nothing else. -/
theorem mem_perms {n σ} : σ ∈ perms n ↔ σ.Perm (List.range n) := mem_arrangements

theorem nth_getO {α} : ∀ (xs : List α) (i : Nat), nth xs i = xs[i]?
  | [], _ => rfl
  | _ :: _, 0 => rfl
  | _ :: xs, i + 1 => by simp only [nth, List.getElem?_cons_succ, nth_getO xs i]

theorem act_get {σ : List Nat} {i} (h : i < σ.length) : act σ i = σ[i] := by
  simp only [act, nth_getO, List.getElem?_eq_getElem h, Option.getD_some]

/-- First `τ`, then `σ`. -/
def after (σ τ : List Nat) : List Nat := τ.map (act σ)

/-- Where each number is in `σ`. -/
def undo (σ : List Nat) : List Nat := (List.range σ.length).map σ.idxOf

section
variable {n : Nat} {σ τ : List Nat} (p : σ.Perm (List.range n)) (q : τ.Perm (List.range n))
include p

theorem perm_length : σ.length = n := by simpa using p.length_eq

theorem act_into (i : Nat) (h : i < n) : act σ i < n := by
  have l : i < σ.length := by rw [perm_length p]; exact h
  rw [act_get l]
  exact List.mem_range.mp (p.mem_iff.mp (List.getElem_mem l))

theorem act_range : (List.range n).map (act σ) = σ := by
  refine List.ext_getElem (by simp [perm_length p]) fun i a b => ?_
  simp only [List.getElem_map, List.getElem_range, act_get b]

theorem undo_perm : (undo σ).Perm (List.range n) := by
  have nodup : σ.Nodup := p.nodup_iff.mpr List.nodup_range
  have same : σ.map σ.idxOf = List.range n := by
    refine List.ext_getElem (by simp [perm_length p]) fun i a b => ?_
    simp only [List.length_map] at a
    simp only [List.getElem_map, List.getElem_range, nodup.idxOf_getElem i a]
  unfold undo
  rw [perm_length p]
  exact (p.symm.map _).trans (.of_eq same)

theorem act_undo (i : Nat) (h : i < n) : act (undo σ) (act σ i) = i := by
  have nodup : σ.Nodup := p.nodup_iff.mpr List.nodup_range
  have l : i < σ.length := by rw [perm_length p]; exact h
  have k : act σ i < (undo σ).length := by simp [undo, perm_length p, act_into p i h]
  rw [act_get k]
  simp only [undo, List.getElem_map, List.getElem_range, act_get l, nodup.idxOf_getElem i l]

theorem act_undoes : Undoes n (act σ) (act (undo σ)) := ⟨act_into p, act_undo p⟩

include q

theorem after_perm : (after σ τ).Perm (List.range n) :=
  (q.map (act σ)).trans (.trans (.of_eq (act_range p)) p)

omit p in
theorem act_after (i : Nat) (h : i < n) : act (after σ τ) i = act σ (act τ i) := by
  have l : i < τ.length := by rw [perm_length q]; exact h
  have k : i < (after σ τ).length := by simpa [after] using l
  rw [act_get k]
  simp only [after, List.getElem_map, act_get l]

end

/-- Renaming by `after σ τ` is renaming by `τ` and then by `σ`. -/
theorem ren_after {n σ τ} (q : τ.Perm (List.range n)) {s : Shape} {v} (h : s.fits n v = true) :
    s.ren (act (after σ τ)) v = s.ren (act σ) (s.ren (act τ) v) := by
  rw [ren_comp _ _ s v h]
  exact ren_same (act_after q) s v h

theorem ren_undo {n σ} (p : σ.Perm (List.range n)) {s : Shape} {v} (h : s.fits n v = true) :
    s.ren (act (undo σ)) (s.ren (act σ) v) = v := (act_undoes p).ren h

theorem ren_range {n} {s : Shape} {v} (h : s.fits n v = true) : s.ren (act (List.range n)) v = v := by
  rw [ren_same (h := id) (fun i l => ?_) s v h, ren_id s v h]
  rw [act_get (by simpa using l), List.getElem_range]; rfl

theorem undo_undo {n σ} (p : σ.Perm (List.range n)) {s : Shape} {v} (h : s.fits n v = true) :
    s.ren (act σ) (s.ren (act (undo σ)) v) = v := by
  -- Undoing is one-sided by definition. On a finite set it is two-sided.
  have q := undo_perm p
  have r := undo_perm q
  have back : ∀ i, i < n → act σ (act (undo σ) i) = i := fun i l => by
    have e := act_undo q i l
    have k := act_undo p (act (undo (undo σ)) (act (undo σ) i)) (act_into r _ (act_into q i l))
    have m : act (undo (undo σ)) (act (undo σ) (act σ i)) = act σ i := act_undo q _ (act_into p i l)
    rw [act_undo p i l] at m
    have m' : act (undo (undo σ)) (act (undo σ) i) = act σ (act (undo σ) i) := by
      have := act_undo q (act σ (act (undo σ) i)) (act_into p _ (act_into q i l))
      rw [act_undo p _ (act_into q i l)] at this
      exact this
    rw [← m', e]
  exact Undoes.ren (n := n) ⟨act_into q, back⟩ h

end F0.V11
