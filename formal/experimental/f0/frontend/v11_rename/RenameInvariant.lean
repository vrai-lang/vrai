import RenameExpr

namespace F0.V11.Rename

theorem containsKey {n s t} : Operator n .hasKey [.map s t, s] .plain := by
  rintro σ _ _ x y i args l r
  cases args; rename_i p0 args
  cases args; rename_i p1 args
  cases args
  obtain ⟨a, rfl⟩ := p0
  obtain ⟨k, rfl⟩ := p1
  obtain ⟨ps, rfl, _, tab, f⟩ := fits_map.mp a
  simp only [apply, opListWith, Shape.ren, find_ren i tab f k, Option.isSome_map] at l r
  cases l; cases r
  exact plain _

/-- An unordered comprehension of fixed values produces the identical sorted set.
Its order-sensitive consumers (e.g. minimum) are therefore safe to use. -/
theorem plainSet {n p Γ d} (e : Expr n p Γ d (.set .plain)) : Expr n p Γ d .plain := by
  intro fuel σ xs ys i h x y l r
  obtain ⟨fit, rfl⟩ := e fuel i h l r
  obtain ⟨vs, rfl, asc, _⟩ := fits_set.mp fit
  have same : vs.map (Shape.plain.ren (act σ)) = vs := List.map_id _
  rw [Shape.ren, same, ascending_ext (toSet_ascending _) asc (fun _ => mem_toSet)]
  exact plain _

end F0.V11.Rename
