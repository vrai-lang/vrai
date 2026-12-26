import V11FastC
import V11ConfinedCert

/-! A table that `V11FastC` checks by slot has every state within the constraints, so one closure serves the states, the
steps, the refinements and each property of `V11ConfinedCert`. -/

namespace F0.V11

theorem FastC.inside {c : Context} {all ns} (first : FastC.starts c all ns = true) (body : FastC.Covered c all all) :
    ∀ v, c.Within v → all.Mem v := by
  simp only [FastC.starts, Bool.and_eq_true] at first
  have only : ∀ {from_ w}, Lands c all from_ w → c.lets from_ w = .ok true → all.Mem w := by
    intro from_ w h ok
    rcases h with h | h
    · exact h.1
    · rw [h.1] at ok; cases ok
  intro v h
  induction h with
  | start h ok => exact only (FastC.lands_all first.2.2 _ h) ok
  | step _ e ok ih =>
    obtain ⟨_, ws, l, k⟩ := body _ ih
    simp only [Program.edges, l, mem_dedup] at e
    exact only (k _ e) ok

end F0.V11
