import V11OrbitOps

/-!
# Two successful evaluations under a renaming

The relation includes the shape check. Without it, equality need not be reflected
by renaming and re-sorting a table could discard entries.
-/

namespace F0.V11.Rename
open SourceSem (Res)

abbrev Permutation (n : Nat) (σ : List Nat) := In (.of n) σ

structure Pair (n : Nat) (σ : List Nat) (s : Shape) (x y : V) : Prop where
  fits : s.fits n x = true
  image : y = s.ren (act σ) x

inductive Args (n : Nat) (σ : List Nat) : List Shape → List V → List V → Prop where
  | nil : Args n σ [] [] []
  | cons : Pair n σ s x y → Args n σ ss xs ys → Args n σ (s :: ss) (x :: xs) (y :: ys)

variable {n : Nat} {σ : List Nat} {s t : Shape} {x y : V} {ss : List Shape} {xs ys : List V}

theorem plain (x : V) : Pair n σ .plain x x := ⟨fits_plain, ren_plain.symm⟩

theorem Pair.eq (h : Pair n σ .plain x y) : x = y := by rw [h.image, ren_plain]

theorem Pair.fixed (h : fixed n s x = true) (i : Permutation n σ) : Pair n σ s x x := by
  rw [F0.V11.fixed, Bool.and_eq_true] at h
  exact ⟨h.1, (same_iff.mp (List.all_eq_true.mp h.2 σ i.mem)).symm⟩

theorem Args.atIndex {j} (h : Args n σ ss xs ys) (e : nth ss j = some s)
    (a : nth xs j = some x) (b : nth ys j = some y) : Pair n σ s x y := by
  induction h generalizing j with
  | nil => cases j <;> cases e
  | cons r _ ih =>
    cases j with
    | zero => cases e; cases a; cases b; exact r
    | succ j => exact ih (j := j) e a b

theorem Args.row (h : Args n σ ss xs ys) :
    fitsArgs n ss xs = true ∧ ys = renArgs (act σ) ss xs := by
  induction h with
  | nil => exact ⟨rfl, rfl⟩
  | cons a _ ih => simp only [fitsArgs, a.fits, ih.1, Bool.and_self, renArgs, a.image, ih.2, and_self]

theorem ofRow (f : fitsArgs n ss xs = true) : Args n σ ss xs (renArgs (act σ) ss xs) := by
  induction ss generalizing xs with
  | nil => cases xs <;> first | exact .nil | cases f
  | cons s ss ih =>
    cases xs with
    | nil => cases f
    | cons x xs =>
      rw [fitsArgs, Bool.and_eq_true] at f
      exact .cons ⟨f.1, rfl⟩ (ih f.2)

theorem Args.uniform (h : Args n σ ss xs ys) (e : ss.all (Shape.same s) = true) :
    (∀ x ∈ xs, s.fits n x = true) ∧ ys = xs.map (s.ren (act σ)) := by
  induction h with
  | nil => simp
  | cons a _ ih =>
    rw [List.all_cons, Bool.and_eq_true] at e
    cases same_shape e.1
    obtain ⟨fits, rfl⟩ := ih e.2
    exact ⟨List.forall_mem_cons.mpr ⟨a.fits, fits⟩, by rw [a.image, List.map_cons]⟩

/-- The operator laws need only successful results on both sides. The caller
obtains these from the two successful runs, never from the syntax checker. -/
def Operator (n : Nat) (o : Op) (ss : List Shape) (s : Shape) : Prop :=
  ∀ {σ xs ys x y}, Permutation n σ → Args n σ ss xs ys →
    apply o xs = .ok x → apply o ys = .ok y → Pair n σ s x y

theorem Args.eq (a : Args n σ ss xs ys) (h : ss.all Shape.isPlain = true) : xs = ys := by
  induction a with
  | nil => rfl
  | cons p _ ih =>
    rw [List.all_cons, Bool.and_eq_true] at h
    cases isPlain_eq h.1
    rw [p.eq, ih h.2]

theorem ordinary {o} (h : ss.all Shape.isPlain = true) : Operator n o ss .plain := by
  intro σ xs ys x y _ a l r
  cases a.eq h
  cases l.symm.trans r
  exact plain _

theorem field {j rows} (e : nth rows j = some s) : Operator n (.proj j) [.con [rows]] s := by
  rintro σ _ _ x y _ args l r
  cases args; rename_i p0 args
  cases args
  obtain ⟨h, rfl⟩ := p0
  obtain ⟨tag, vs, rfl, f⟩ := fits_con.mp h
  cases tag with
  | succ k => cases f
  | zero =>
    simp only [apply, opProj, Shape.ren, renRow] at l r
    split at l <;> try contradiction
    split at r <;> try contradiction
    cases l; cases r
    exact (ofRow f).atIndex e (by assumption) (by assumption)

theorem sameValue (i : Permutation n σ) {u v} (a : Pair n σ s x y) (b : Pair n σ s u v) :
    y.same v = x.same u := by
  rw [a.image, b.image]
  apply Bool.eq_iff_iff.mpr
  rw [same_iff, same_iff]
  exact inj_on i a.fits b.fits

theorem equality : Operator n .eq [s, s] .plain ∧ Operator n .ne [s, s] .plain := by
  constructor <;> intro σ xs ys x y i args l r <;> cases args <;> rename_i a args <;>
    cases args <;> rename_i b args <;> cases args <;>
    simp only [apply, opTwo, sameValue i a b] at l r <;> cases l <;> cases r <;> exact plain _

theorem member : Operator n .mem [s, .set s] .plain := by
  rintro σ _ _ x y i args l r
  cases args; rename_i a args
  cases args; rename_i p1 args
  cases args
  obtain ⟨h, rfl⟩ := p1
  obtain ⟨xs, rfl, _, f⟩ := fits_set.mp h
  have same := mem_eq (mem_toSet.trans (mem_ren i a.fits f))
  simp only [apply, opTwo, Shape.ren, a.image, same] at l r
  cases l; cases r; exact plain _

theorem size : Operator n .len [.set s] .plain := by
  rintro σ _ _ x y i args l r
  cases args; rename_i p0 args
  cases args
  obtain ⟨h, rfl⟩ := p0
  obtain ⟨xs, rfl, up, f⟩ := fits_set.mp h
  simp only [apply, opList, Shape.ren, length_toSet (nodup_ren i f (ascending_nodup up)),
    List.length_map] at l r
  cases l; cases r; exact plain _

theorem empty : Operator n .isEmpty [.set s] .plain := by
  rintro σ _ _ x y _ args l r
  cases args; rename_i p0 args
  cases args
  obtain ⟨h, rfl⟩ := p0
  obtain ⟨xs, rfl, _, _⟩ := fits_set.mp h
  have e : (toSet (xs.map (s.ren (act σ)))).isEmpty = xs.isEmpty :=
    isEmpty_congr (by rw [toSet_nil, List.map_eq_nil_iff])
  simp only [apply, opList, Shape.ren, e] at l r
  cases l; cases r; exact plain _

theorem asSet : Operator n .toSet [.seq s] (.set s) := by
  rintro σ _ _ x y _ args l r
  cases args; rename_i p0 args
  cases args
  obtain ⟨h, rfl⟩ := p0
  obtain ⟨xs, rfl, f⟩ := fits_seq.mp h
  simp only [apply, opList, Shape.ren] at l r
  cases l; cases r
  exact ⟨fits_set.mpr ⟨_, rfl, toSet_ascending _, fun v m => f v (mem_toSet.mp m)⟩,
    by rw [Shape.ren, toSet_map_toSet]⟩

theorem union : Operator n .union [.set s, .set s] (.set s) := by
  rintro σ _ _ x y _ args l r
  cases args; rename_i p0 args
  cases args; rename_i p1 args
  cases args
  obtain ⟨a, rfl⟩ := p0
  obtain ⟨b, rfl⟩ := p1
  obtain ⟨xs, rfl, _, f⟩ := fits_set.mp a
  obtain ⟨ys, rfl, _, g⟩ := fits_set.mp b
  simp only [apply, opLists, Shape.ren] at l r
  cases l; cases r
  refine ⟨fits_set.mpr ⟨_, rfl, toSet_ascending _, fun v m => ?_⟩, ?_⟩
  · exact (List.mem_append.mp (mem_toSet.mp m)).elim (f v) (g v)
  · rw [Shape.ren, toSet_map_toSet, List.map_append]
    exact congrArg V.list (toSet_eq_iff.mpr fun z => by simp only [List.mem_append, mem_toSet])

theorem difference : Operator n .diff [.set s, .set s] (.set s) := by
  rintro σ _ _ x y i args l r
  cases args; rename_i p0 args
  cases args; rename_i p1 args
  cases args
  obtain ⟨a, rfl⟩ := p0
  obtain ⟨b, rfl⟩ := p1
  obtain ⟨xs, rfl, up, f⟩ := fits_set.mp a
  obtain ⟨ys, rfl, _, g⟩ := fits_set.mp b
  simp only [apply, opLists, Shape.ren] at l r
  cases l; cases r
  refine ⟨fits_set.mpr ⟨_, rfl, ascending_filter _ up, fun v m => f v (List.mem_filter.mp m).1⟩, ?_⟩
  rw [Shape.ren]
  exact congrArg V.list (filter_ren fun z hz => congrArg Bool.not
    (mem_eq (mem_toSet.trans (mem_ren i (f z hz) g))))

theorem lookupPair {key m} (i : Permutation n σ) (a : (Shape.map s t).fits n m = true)
    (k : s.fits n key = true) (l : apply .get [m, key] = .ok x)
    (r : apply .get [(Shape.map s t).ren (act σ) m, s.ren (act σ) key] = .ok y) :
    Pair n σ t x y := by
  obtain ⟨ps, rfl, _, tab, f⟩ := fits_map.mp a
  simp only [apply, opListWith, Shape.ren, find_ren i tab f k] at l r
  cases e : find key ps with
  | none => rw [e] at l; cases l
  | some v =>
    rw [e] at l r
    cases l; cases r
    exact ⟨(f _ _ ((find_iff tab).mp e)).2, rfl⟩

theorem lookup : Operator n .get [.map s t, s] t := by
  rintro σ _ _ x y i args l r
  cases args; rename_i p0 args
  cases args; rename_i p1 args
  cases args
  obtain ⟨a, rfl⟩ := p0
  obtain ⟨k, rfl⟩ := p1
  exact lookupPair i a k l r

end F0.V11.Rename
