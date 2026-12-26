import RenameAction

namespace F0.V11.Rename

theorem enabledRun {r v} (h : evEnabled r = .ok v) :
    ∃ ws, r = .done ws false ∧ v = .bool (!ws.isEmpty) := by
  cases r with
  | gap => cases h
  | done ws fault =>
    cases fault <;> cases h
    exact ⟨_, rfl, rfl⟩

/-- The existence of a successor is insensitive to reordering. In
particular, an action fault cannot be used as evidence of a disabled action. -/
theorem enabled {n p Γ a s} (rule : Action n p Γ a s) :
    Expr n p Γ (.enabled a) .plain := by
  rintro (_ | k) σ xs ys i h _ _ l r
  · cases l
  · change evEnabled (run p k xs a) = _ at l
    change evEnabled (run p k ys a) = _ at r
    obtain ⟨us, u, rfl⟩ := enabledRun l
    obtain ⟨vs, v, rfl⟩ := enabledRun r
    have match_ := rule k i h u v
    have empty : us.isEmpty = vs.isEmpty := by
      cases us with
      | nil =>
        cases vs with
        | nil => rfl
        | cons w _ =>
          obtain ⟨_, ne, _⟩ := match_.right w List.mem_cons_self
          cases ne
      | cons w _ =>
        cases vs with
        | nil =>
          obtain ⟨_, ne, _⟩ := match_.left w List.mem_cons_self
          cases ne
        | cons => rfl
    rw [empty]
    exact plain _

end F0.V11.Rename
