import RecordRules

namespace F0029.Induction.Parametric.Record.Controls
open Machine TypedTLA Pipeline Pipeline.SymEval
set_option Elab.async false

-- Exactly one key can return. Its identity can depend on the state.
def onlyKey {n : Nat} (chosen : Fin n) (v : Val) : Outcomes :=
  reqR (.ok (.bool (decide (v = key chosen)))) ([v],false)

theorem fixedFails :
    ¬ can (onlyKey (1 : Fin 2) (key (0 : Fin 2))) := by
  rw [onlyKey,canGuard]
  simp [key_inj]

theorem actorProgress {n : Nat} (chosen : Fin n) :
    can (collect (onlyKey chosen) (sortVals (atoms n))) := by
  have offer := Offers.actor (n := n) (g := onlyKey chosen) (fun i =>
    Offers.guard (decided (key i = key chosen)) (Offers.give (key i)))
  exact offer ⟨chosen,rfl,trivial⟩

theorem emptyChoice (g : Val → Outcomes) :
    ¬ can (collect g (sortVals (atoms 0))) := by
  rw [canCollect]
  rintro ⟨v,mem,_⟩
  obtain ⟨i,_⟩ := atoms_mem.mp (mem_sortVals.mp mem)
  exact Fin.elim0 i

theorem allBlocked (g : Val → Outcomes) (n : Nat)
    (disabled : ∀ i : Fin n, ¬ can (g (key i))) :
    ¬ can (collect g (sortVals (atoms n))) := by
  rw [canCollect]
  rintro ⟨v,mem,ok⟩
  obtain ⟨i,rfl⟩ := atoms_mem.mp (mem_sortVals.mp mem)
  exact disabled i ok

-- One actor suffices for progress. Keeping only its successful result
-- would silently lose the other actor's invariant violation.
def echo (v : Val) : Outcomes := ([v],false)
theorem badSecond :
    let results := collect echo (sortVals (atoms 2))
    can results ∧ ¬ AllResults (fun v => v = .atom 0) results := by
  have offers := Offers.actor (n := 2) (g := echo) (fun i => Offers.give (key i))
  refine ⟨offers ⟨0,trivial⟩,?_⟩
  intro safe
  have bad := safe.2 (.atom 1) (by decide +kernel)
  contradiction

#print axioms fixedFails
#print axioms actorProgress
#print axioms emptyChoice
#print axioms allBlocked
#print axioms badSecond
run_cmd Induction.audit ``fixedFails
run_cmd Induction.audit ``actorProgress
run_cmd Induction.audit ``emptyChoice
run_cmd Induction.audit ``allBlocked
run_cmd Induction.audit ``badSecond
end F0029.Induction.Parametric.Record.Controls
