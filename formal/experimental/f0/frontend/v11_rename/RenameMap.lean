import RenameValue

/-!
# Updating a table

The renaming equation comes from the orbit evaluator. We also establish
the output shape, including strict key order, for subsequent operations.
-/

namespace F0.V11.Rename

mutual
theorem merge_self : ∀ s : Shape, s.merge s = s
  | .plain | .atom => rfl
  | .con rs => by rw [Shape.merge, merge_rows rs]
  | .seq s | .set s => by rw [Shape.merge, merge_self s]
  | .map k v => by rw [Shape.merge, merge_self k, merge_self v]
theorem merge_rows : ∀ rs, mergeRows rs rs = rs
  | [] => rfl
  | r :: rs => by simp only [mergeRows, merge_args r, merge_rows rs]
theorem merge_args : ∀ ss, mergeArgs ss ss = ss
  | [] => rfl
  | s :: ss => by simp only [mergeArgs, merge_self s, merge_args ss]
end

theorem cast_self (g s x) : castable g s s x = true :=
  by
    rw [castable, Bool.or_eq_true]
    exact .inr (List.all_eq_true.mpr fun _ _ => same_iff.mpr rfl)

theorem putPair {n σ k v m key val x y} (i : Permutation n σ)
    (h : (Shape.map k v).fits n m = true) (a : k.fits n key = true) (b : v.fits n val = true)
    (l : apply .put [m, key, val] = .ok x)
    (r : apply .put [(Shape.map k v).ren (act σ) m, k.ren (act σ) key, v.ren (act σ) val] = .ok y) :
    Pair n σ (.map k v) x y := by
  obtain ⟨ps, rfl, up, tab, f⟩ := fits_map.mp h
  cases l; cases r
  have asc := (keys_ascending tab.pairs).mpr ⟨up, tab⟩
  obtain ⟨up', tab'⟩ := (keys_ascending (put_pairs (k := key) (v := val) tab.pairs)).mp
    (put_ascending asc tab.pairs)
  refine ⟨fits_map.mpr ⟨_, rfl, up', tab', fun u w m => ?_⟩, ?_⟩
  · rcases (mem_put asc tab.pairs u w).mp m with ⟨rfl, rfl⟩ | ⟨_, m⟩
    · exact ⟨a, b⟩
    · exact f u w m
  · have sim := putO_ren i [(.map k v, .list ps), (k, key), (v, val)]
    have done : putO (.of n) [(.map k v, .list ps), (k, key), (v, val)] =
        .ok (.map k v, .list (put key val ps)) := by
      simp only [putO, tableO, merge_self, cast_self, Group.of, h, a, b, Bool.and_self, ite_true,
        SourceSem.Res.bind]
    rw [done] at sim
    obtain ⟨w, l, e⟩ := sim
    cases l
    exact e

theorem update {n k v} : Operator n .put [.map k v, k, v] (.map k v) := by
  rintro σ _ _ x y i args l r
  cases args; rename_i p0 args
  cases args; rename_i p1 args
  cases args; rename_i p2 args
  cases args
  obtain ⟨h, rfl⟩ := p0
  obtain ⟨a, rfl⟩ := p1
  obtain ⟨b, rfl⟩ := p2
  exact putPair i h a b l r

end F0.V11.Rename
