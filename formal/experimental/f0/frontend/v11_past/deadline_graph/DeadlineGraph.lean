import V11PastCert
import V11FairRefineCert

/-! Common graph obligations for experimental deadline certificates.
The tree may overapproximate reachability. Neither a continuation nor a
particular path through the tree is an input to this check. -/

namespace F0.V11.DeadlineGraph

def complete (c : TemporalContext) (j : JudgedP) (all : Tree) : Bool :=
  !c.base.starts.isEmpty && c.refined.steps.context.constraints.isEmpty &&
  c.base.starts.all all.has && clean c.base all all &&
  all.every c.refined.steps.heldAt && opensAll c.refined &&
  all.every (goodR c.refined all) &&
  all.every j.answered && all.every c.fairness.answered

structure Checked (c : TemporalContext) (j : JudgedP) (all : Tree) : Prop where
  starts : c.base.starts ≠ []
  free : c.refined.steps.context.constraints = []
  covered : ∀ v, Reached c.base v → all.Mem v
  safe : c.refined.Safe
  answers : ∀ v, Reached c.base v → j.Answers v ∧ c.fairness.Answers v

theorem complete_sound {c j all} (ok : complete c j all = true) : Checked c j all := by
  simp only [complete, Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff] at ok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨nonempty, free⟩, starts⟩, body⟩, held⟩, opens⟩, maps⟩, atoms⟩, actions⟩ := ok
  have noConstraints := List.isEmpty_iff.mp free
  have covered := reached_mem starts body
  have within := inside (c := c.refined.steps.context) starts body
  refine ⟨nonempty, noConstraints, covered, ⟨⟨?_, StepContext.holds_tree within held⟩,
    holds_tree within opens maps⟩, fun v r => ?_⟩
  · unfold Context.Safe
    rw [noConstraints]
    exact closed_safe starts body
  · exact ⟨JudgedP.answered_iff.mp (Tree.every_mem atoms (covered v r)),
      Fairness.answered_iff.mp (Tree.every_mem actions (covered v r))⟩

variable {c : TemporalContext} {j : JudgedP} {all : Tree}

/-- A behavior may stutter even without a raw self-edge. In that case
the refinement still needs a defined image and spec successors. -/
theorem Checked.move (h : Checked c j all) {v w : V} (r : Reached c.base v)
    (m : c.base.Moves v w) :
    c.refined.steps.judge ⟨v, w⟩ = .ok none ∧ c.refined.moves ⟨v, w⟩ = .ok none := by
  have within := reached_within (s := c.refined.steps) h.free r
  rcases m with rfl | edge
  · refine ⟨by simp [StepContext.judge, same_self], firstOpen_none.mpr ?_⟩
    intro f hf
    obtain ⟨⟨a, ws⟩, seen⟩ := (h.safe.2 f hf).states _ within
    simp [Refined.moves, seen, same_self]
  · have taken : c.refined.steps.Takes ⟨v, w⟩ := ⟨within, edge⟩
    exact ⟨h.safe.1.2 _ taken, firstOpen_none.mpr fun f hf => (h.safe.2 f hf).steps _ taken⟩

/-- Applies at every index, including any suffix outside a proposed witness.
No fairness, progress or satisfaction premise is needed. -/
theorem Checked.behavior (h : Checked c j all) {σ : Nat → V} (b : c.base.Behaves σ) :
    c.refined.opens (σ 0) = .ok none ∧
    ∀ i, all.Mem (σ i) ∧ c.base.diagnostic (σ i) = .ok none ∧
      c.refined.steps.judge ⟨σ i, σ (i + 1)⟩ = .ok none ∧
      c.refined.moves ⟨σ i, σ (i + 1)⟩ = .ok none ∧
      j.Answers (σ i) ∧ c.fairness.Answers (σ i) := by
  have safe := h.safe.1.1
  unfold Context.Safe at safe
  rw [h.free] at safe
  refine ⟨firstOpen_none.mpr fun f hf => (h.safe.2 f hf).starts _ b.1, fun i => ?_⟩
  have r := b.reached i
  obtain ⟨quiet, refines⟩ := h.move r (b.2 i)
  exact ⟨h.covered _ r, safe _ r, quiet, refines, h.answers _ r⟩

end F0.V11.DeadlineGraph
