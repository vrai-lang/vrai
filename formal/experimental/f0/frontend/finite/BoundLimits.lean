import CanonicalQuote

/- Evidence about the frozen reader, never a model verdict. -/
namespace Frontend.Limits
open F0.Canonical SourceSem Surface

def blocked (g : Graph) (m : String) : Bool :=
  match read g m with
  | .error _ => true
  | .ok c => decide (c.starts ≠ []) && c.starts.all fun v =>
      match c.diagnostic v with
      | .gap _ => true
      | _ => false

private theorem hasStart {c : Context} : ∀ {tr}, c.path tr → ∃ v ∈ tr, v ∈ c.starts
  | [], h => False.elim h
  | [x], h => ⟨x, by simp, h⟩
  | x :: y :: xs, h => by
    obtain ⟨v,mem,start⟩ := hasStart (c := c) (tr := y :: xs) h.1
    exact ⟨v,List.mem_cons_of_mem _ mem,start⟩

-- A violation needs a verdict even at the first state of its trace.
theorem noOutcome {g m} (h : blocked g m = true) (s : Coverage) :
    ¬ Safe g m s ∧ ∀ tr f, ¬ Violation g m s tr f := by
  have gap : ∀ c, Bound g m s c →
      c.starts ≠ [] ∧ ∀ v ∈ c.starts, ∀ e, c.diagnostic v ≠ .ok e := by
    intro c b
    unfold blocked at h
    rw [b.1] at h
    simp only [Bool.and_eq_true, decide_eq_true_eq,
      List.all_eq_true] at h
    refine ⟨h.1, ?_⟩
    intro v mem e eq
    have p := h.2 v mem
    rw [eq] at p
    contradiction
  constructor
  · rintro ⟨c,b,hc⟩
    obtain ⟨v,mem⟩ := List.exists_mem_of_ne_nil _ (gap c b).1
    exact (gap c b).2 v mem none (hc v (.start mem))
  · rintro tr f ⟨c,b,hc⟩
    cases tr with
    | nil => contradiction
    | cons x xs =>
      obtain ⟨v,mem,start⟩ := hasStart (c := c) (tr := x :: xs) hc.1
      rcases List.mem_cons.mp mem with rfl | tail
      · exact (gap c b).2 v start _ hc.2.2
      · exact (gap c b).2 v start _ (hc.2.1 v tail)

theorem noFull {g m xs ps c} (b : Bound g m (.projected xs ps) c) :
    ¬ ∃ d, Bound g m .full d := by
  rintro ⟨d,h⟩
  have eq := Except.ok.inj (h.1.symm.trans b.1)
  subst d
  exact Coverage.noConfusion (h.2.symm.trans b.2)

end Frontend.Limits
