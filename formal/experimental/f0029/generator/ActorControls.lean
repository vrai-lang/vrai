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

#print axioms fixedFails
#print axioms actorProgress
#print axioms emptyChoice
run_cmd Induction.audit ``fixedFails
run_cmd Induction.audit ``actorProgress
run_cmd Induction.audit ``emptyChoice
end F0029.Induction.Parametric.Record.Controls
