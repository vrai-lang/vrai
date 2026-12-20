import ParametricBase
-- The installed driver builds RecordBase.lean as the ParametricBase phase.

namespace F0029.Induction.Run
open Machine TypedTLA Pipeline Pipeline.SymEval Parametric
set_option maxRecDepth 32768
set_option maxHeartbeats 64000000
set_option Elab.async false
set_option linter.unusedSimpArgs false

-- Expose membership under set union and aliasing at each table write.
-- Keep an unclosed VC as an unsolved goal for the proposal diagnostic.
macro "preserve_record" : tactic => `(tactic| (
  simp [wellFormed,invariant,write,mem_canonSet,key_inj,int_mem_range] at *
  repeat' apply And.intro
  all_goals first | (solve | grind) | skip))

-- Positivity discharges actor-independent choices. For dependent guards
-- reason about the impossibility of all alternatives being blocked.
macro "progress_record " h:ident : tactic => `(tactic| (
  haveI inhabited : Nonempty (Fin _) := ⟨⟨0,$h⟩⟩
  first
    | (solve
       | obtain ⟨i⟩ := inhabited
         try simp only [← exists_or]
         refine Exists.intro i ?_
         preserve_record)
    | (solve | preserve_record)
    | (solve
       | apply Classical.byContradiction
         intro blocked
         simp [wellFormed,invariant,mem_canonSet,key_inj,int_mem_range,not_or,
           not_and,Classical.not_forall] at *
         grind)
    | skip))

run_cmd do
  let (code,count) ← Lean.ofExcept (Record.generate checked true)
  Lean.logInfo m!"{count} record preservation obligations"
  for line in code.take count do
    Lean.logInfo line
    Columns.elaborate [line]
  Columns.elaborate (code.drop count)

theorem everySize (n : Nat) (pos : 0 < n) :
    ∃ c : Checked (graphAt n) request.2, c.source.size = n ∧ Exact c ∧ Result c := by
  obtain ⟨preserve,localSafe⟩ := step n pos
  exact ⟨instanceAtSize n pos,instanceSize n pos,exactAt n pos,
    conclude _ (selectedAt n) (base n pos) preserve localSafe⟩

theorem singleton : Result (instanceAtSize 1 (by decide)) := by
  obtain ⟨c,_,_,h⟩ := everySize 1 (by decide)
  rwa [Option.some.inj ((admitted 1 (by decide)).symm.trans h.checked)]

theorem anchor : Result checked := by
  have ex : ∃ c : Checked (graphAt header.labels.length) request.2, Result c := by
    obtain ⟨c,_,_,h⟩ := everySize header.labels.length (by decide +kernel)
    exact ⟨c,h⟩
  rw [original] at ex
  obtain ⟨c,h⟩ := ex
  rwa [Option.some.inj ((produce_complete checked).symm.trans h.checked)]

#print axioms everySize
run_cmd audit ``everySize
run_cmd audit ``singleton
run_cmd audit ``anchor
end F0029.Induction.Run
