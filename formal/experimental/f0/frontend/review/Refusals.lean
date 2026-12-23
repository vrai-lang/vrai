import SourceStatement

namespace SourceDraft.Controls
open SourceSem F0.Canonical

variable {g m s ks p out c}

-- A substituted context cannot supply omissions, pending obligations or
-- feasibility, even on the violation path.
theorem required (readOk : read g m = .ok c) (h : Claim g m s ks p out) :
    s.omitted = omitted c.plan ∧ p = c.plan.pending ∧ ks = [] ∧
    c.starts ≠ [] ∧ checkAssumptions c.ctx c.ctx.frame.assumptions = none := by
  obtain ⟨_,e,_,a,b,d,_,f,i,_⟩ := h
  rw [readOk] at e
  cases e
  exact ⟨a,b,d,f,i⟩

theorem droppedPending (r : read g m = .ok c) (pending : c.plan.pending ≠ []) :
    ¬ Claim g m s ks [] out :=
  fun h => pending (required r h).2.1.symm

theorem emptyStarts (r : read g m = .ok c) (empty : c.starts = []) :
    ¬ Claim g m s ks p out :=
  fun h => (required r h).2.2.2.1 empty

theorem badAssumption (r : read g m = .ok c)
    (bad : checkAssumptions c.ctx c.ctx.frame.assumptions ≠ none) :
    ¬ Claim g m s ks p out :=
  fun h => bad (required r h).2.2.2.2

theorem emptyTrace {f} : ¬ Claim g m s ks p (.violation [] f) := by
  rintro ⟨_,_,_,_,_,_,_,_,_,h⟩
  exact h

theorem replay {v vs f} (r : read g m = .ok c) (h : Claim g m s ks p (.violation (v::vs) f)) :
    c.path (v::vs) ∧ (∀ w ∈ vs, c.diagnostic w = .ok none) ∧
    c.diagnostic v = .ok (some f) := by
  obtain ⟨_,e,_,_,_,_,_,_,_,proof⟩ := h
  rw [r] at e
  cases e
  exact proof

theorem dirtyPrefix {v vs f w} (r : read g m = .ok c) (mem : w ∈ vs)
    (bad : c.diagnostic w ≠ .ok none) : ¬ Claim g m s ks p (.violation (v::vs) f) :=
  fun h => bad ((replay r h).2.1 w mem)

theorem changedDiagnosis {v vs f} (r : read g m = .ok c)
    (bad : c.diagnostic v ≠ .ok (some f)) : ¬ Claim g m s ks p (.violation (v::vs) f) :=
  fun h => bad (replay r h).2.2

end SourceDraft.Controls

-- Preserve a multi-setting projection even when one slot has two requests.
example : SourceDraft.orderedOmissions [("symmetry",6), ("expect",8)]
    [("refines",7), ("refines",7)] =
    [("symmetry",6), ("refines",7), ("expect",8)] := by decide +kernel
