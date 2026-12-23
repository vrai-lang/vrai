import CanonicalEngines

namespace TupleProof.Batch
open SourceSem

-- Validate raw runs, before deduplication. Faults beside successes count.
def Good (P : Val → Prop) (r : Run) :=
  ∃ ws, r = .done ws false ∧ ∀ v ∈ ws, P v

theorem concat {P : Val → Prop} {rs : List Run} (h : ∀ r ∈ rs, Good P r) :
    Good P (Run.concat rs) := by
  induction rs with
  | nil => exact ⟨[],rfl,by simp⟩
  | cons r rs ih =>
    simp only [List.forall_mem_cons] at h
    obtain ⟨vs,e,hv⟩ := h.1
    obtain ⟨ws,t,hw⟩ := ih h.2
    rw [Run.concat,e,t]
    exact ⟨vs ++ ws,rfl,fun v m => (List.mem_append.mp m).elim (hv v) (hw v)⟩

theorem empty {rs : List Run} (h : Run.concat rs = .done [] false) :
    ∀ r ∈ rs, r = .done [] false := by
  induction rs with
  | nil => simp
  | cons x xs ih =>
    rw [Run.concat] at h
    cases x <;> cases e : Run.concat xs <;> rw [e] at h <;>
      simp [Run.join] at h
    obtain ⟨⟨rfl,rfl⟩,rfl,rfl⟩ := h
    simpa using ih e

theorem raw {v : Val} {vs} (h : v ∈ dedup vs) : v ∈ vs := by
  induction vs with
  | nil => exact h
  | cons x xs ih =>
    rw [dedup,List.mem_cons] at h
    exact List.mem_cons.mpr (h.imp_right fun t => ih (List.mem_filter.mp t).1)

end TupleProof.Batch
