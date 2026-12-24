import Projection

namespace Frontend
open SourceSem Surface

/-- A successful projection with no exclusions proves exactly the old statement. -/
theorem unchanged_safe {g m p} (h : project g m = .ok p)
    (empty : p.metadata.excluded = []) : ViewSafe g m ↔ Safe g m := by
  unfold ViewSafe
  simp [h,identity h empty]

/-- Any successful projection of a selection already accepted by entriesRead
has no exclusions. No assumption about a specific corpus key order is needed. -/
theorem original_entries {es} (ok : entriesRead es = .ok ()) :
    (partition es).excluded = [] := by
  unfold entriesRead at ok
  dsimp only at ok
  split at ok
  · contradiction
  rename_i found
  apply List.filter_eq_nil_iff.mpr
  rintro ⟨entry,i⟩ mem
  obtain ⟨_,_,val⟩ := List.mem_zipIdx mem
  have inside : entry ∈ es := by rw [val]; apply List.getElem_mem
  have core := List.find?_eq_none.mp found _ inside
  cases entry <;> try decide
  all_goals try simp [excluded]
  simp [keys] at core
  rename_i k _ _
  by_cases h₁ : k.text = "init"
  · simp [h₁]
  by_cases h₂ : k.text = "next"
  · simp [h₂]
  by_cases h₃ : k.text = "assumptions"
  · simp [h₃]
  by_cases h₄ : k.text = "invariants"
  · simp [h₄]
  simp [core h₁ h₂ h₃ h₄]

end Frontend

namespace Frontend

theorem pipeline_success {modules models : Stage} {g m p}
    (h : pipeline modules models g m = .ok p) :
    ∃ linked canonical, modules g m = .ok linked ∧ models linked m = .ok canonical ∧
      project canonical m = .ok p := by
  cases a : modules g m with
  | error e => simp [pipeline,compose,a,Bind.bind,Except.bind] at h
  | ok linked =>
    cases b : models linked m with
    | error e => simp [pipeline,compose,a,b,Bind.bind,Except.bind] at h
    | ok canonical =>
      exact ⟨linked,canonical,rfl,b,by simpa [pipeline,compose,a,b,Bind.bind,Except.bind] using h⟩

end Frontend
