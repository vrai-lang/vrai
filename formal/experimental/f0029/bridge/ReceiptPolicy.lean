import RustSearchReading

namespace F0029.Bridge
open RustSearch
set_option Elab.async false

theorem policies {p} (a : Links p) :
    a.translation.model.M.assumes = [] ∧ a.translation.model.M.deadlock = false := by
  have ok := a.inventory
  unfold align at ok
  simp only [bind, Except.bind] at ok
  split at ok
  · rename_i guard
    simp only [Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_iff] at guard
    repeat cases ‹_ ∧ _›
    exact ⟨by assumption,by assumption⟩
  · contradiction

end F0029.Bridge
