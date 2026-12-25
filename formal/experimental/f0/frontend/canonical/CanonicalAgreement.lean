import Canonical

namespace F0.Canonical
open SourceSem

/-- Supported means the previous semantics gives a verdict (possibly a
failure) at every reachable state. No condition on unreachable states. -/
def Supported (c : Context) : Prop :=
  ∀ v, Reachable c.ctx c.starts v → ∃ f, diagnose c.ctx v = .ok f

theorem agreeReach {c : Context} (ok : Supported c) (v : Val) :
    Reached c v ↔ Reachable c.ctx c.starts v := by
  constructor
  · intro h
    induction h with
    | start h => exact .start h
    | step _ edge ih =>
      obtain ⟨_,e⟩ := ok _ ih
      rw [edges_completed (c := c) e] at edge
      exact .step ih edge
  · intro h
    induction h with
    | start h => exact .start h
    | step prior edge ih =>
      obtain ⟨_,e⟩ := ok _ prior
      apply Reached.step ih
      rw [edges_completed e]
      exact edge

theorem agreeSafe {c : Context} (ok : Supported c) :
    c.Safe ↔ ∀ v, Reachable c.ctx c.starts v → diagnose c.ctx v = .ok none := by
  refine ⟨?_, preserveSafe⟩
  intro safe v hv
  obtain ⟨_,e⟩ := ok _ hv
  exact e.trans ((completed (c := c) e).symm.trans (safe v ((agreeReach ok v).mpr hv)))

private theorem pathAgreement {c : Context} (ok : Supported c) :
    ∀ {v vs}, c.path (v::vs) → IsTrace c.ctx c.starts (v::vs) ∧
      ∀ x ∈ v::vs, Reachable c.ctx c.starts x
  | _, [], h => ⟨h, by simp only [List.mem_singleton]; rintro _ rfl; exact .start h⟩
  | w, v::vs, h => by
    obtain ⟨tr,all⟩ := pathAgreement ok h.1
    have prior := all v (by simp)
    obtain ⟨_,e⟩ := ok v prior
    have edge := h.2
    rw [edges_completed (c := c) e] at edge
    refine ⟨⟨tr,edge⟩,?_⟩
    intro x hx
    rcases List.mem_cons.mp hx with rfl | rest
    · exact .step prior edge
    · exact all x rest

theorem agreeViolation {c : Context} (ok : Supported c) (v vs f) :
    c.Violation (v::vs) f ↔ IsTrace c.ctx c.starts (v::vs) ∧
      (∀ w ∈ vs, diagnose c.ctx w = .ok none) ∧ diagnose c.ctx v = .ok (some f) := by
  constructor
  · intro h
    obtain ⟨tr,all⟩ := pathAgreement ok h.1
    have same : ∀ x ∈ v::vs, diagnose c.ctx x = c.diagnostic x := by
      intro x hx
      obtain ⟨_,e⟩ := ok x (all x hx)
      exact e.trans (completed e).symm
    exact ⟨tr,fun w hw => (same w (List.mem_cons_of_mem _ hw)).trans (h.2.1 w hw),
      (same v (by simp)).trans h.2.2⟩
  · rintro ⟨tr,clean,fail⟩
    exact ⟨preservePath tr clean,fun w hw => completed (clean w hw),completed fail⟩

end F0.Canonical
