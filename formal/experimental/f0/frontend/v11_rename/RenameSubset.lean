import RenameValue

namespace F0.V11.Rename

/-- Re-sorting after a permutation can change the order in which a subset
test visits its elements. Membership in the other set is reflected as
well as preserved because the elements fit the same shape on both sides. -/
theorem subset {s n} : Operator n .subset [.set s, .set s] .plain := by
  rintro σ _ _ _ _ i args l r
  cases args; rename_i a args
  cases args; rename_i b args
  cases args
  obtain ⟨ax, rfl⟩ := a
  obtain ⟨by_, rfl⟩ := b
  obtain ⟨xs, rfl, _, f⟩ := fits_set.mp ax
  obtain ⟨ys, rfl, _, g⟩ := fits_set.mp by_
  have eq : (toSet (xs.map (s.ren (act σ)))).all (mem · (toSet (ys.map (s.ren (act σ))))) =
      xs.all (mem · ys) := by
    rw [Bool.eq_iff_iff]
    simp only [List.all_eq_true, mem_iff, mem_toSet, List.mem_map]
    constructor
    · intro h x m
      exact (mem_ren i (f x m) g).mp (List.mem_map.mpr (h _ ⟨x, m, rfl⟩))
    · rintro h _ ⟨x, m, rfl⟩
      exact ⟨x, h x m, rfl⟩
  simp only [apply, opLists, Shape.ren, eq] at l r
  cases l; cases r
  exact plain _

end F0.V11.Rename
