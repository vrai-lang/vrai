import FamilySamples

namespace F0029.Induction.Run.Sample
open Family.Decl Pipeline TypedTLA Pipeline.Surface.Tr

set_option maxRecDepth 32768
set_option Elab.async false

/-- Rebuild just the guarded return inside the two existing binders. -/
def variant (guard : Tm .empty updateEnv .bool) (value : Tm .empty updateEnv pairShape) :
    Ta .empty (Model.selfTy stateShape) stateShape :=
  Ta.oneOf actorVar (actorSet 2)
    (Ta.letAct paramVar (variableAt boundActor) (Ta.req guard (Ta.ret (value.cast pairLayout))))

theorem unchanged : variant testTm updateTm = translatedAction 2 := rfl

-- Drop the republish disjunct, as in record_family_cases.stalled_case.
def stalled := variant (Tm.eq (Tm.mapIdx (Tm.fst recordTm) workerTm) leftTag) updateTm

-- Only the map update's key changes. The guard and set still read the chosen worker.
def redirected := variant testTm
  (Tm.pair (Tm.mapUpdate (Tm.fst recordTm) (Tm.atomLit 1) rightTag)
    (Tm.setUnion (Tm.snd recordTm) (setLit .atom [workerTm])))

open Family.Template in
theorem rejectVariants :
    let test := fun a => checkAction machineCfg ["self",domainVar] stepSource
      (abstrA domainVar (domainAt 2) a)
    test stalled.a = false ∧ test redirected.a = false := by
  decide +kernel

#print axioms rejectVariants
run_cmd audit ``rejectVariants

def successors (a : Ta .empty (Model.selfTy stateShape) stateShape) (v : Val) :=
  evalActionM Surface.elabCfg (Model.env v) a.a

theorem stalledCase :
    successors stalled complete = ([],false) ∧
    successors stalled complete ≠ (instanceAtSize 2 (by decide)).source.successors complete := by
  rw [← allOutcomes]
  exact ⟨by kernel_rfl,of_decide_eq_true (by kernel_rfl)⟩

def first := publishValue (Parametric.initialMap 2 waiting) [] (.atom 0)
def second := publishValue (Parametric.initialMap 2 waiting) [] (.atom 1)
def wrong := recordValue [(.atom 0,waiting),(.atom 1,sent)] [.atom 0]

theorem redirectCase :
    run start = ([first,second],false) ∧
    successors redirected start = ([wrong,second],false) ∧
    successors redirected start ≠ (instanceAtSize 2 (by decide)).source.successors start := by
  rw [← allOutcomes]
  exact ⟨by kernel_rfl,by kernel_rfl,of_decide_eq_true (by kernel_rfl)⟩

theorem orderAndCount :
    ([second,first],false) ≠ (instanceAtSize 2 (by decide)).source.successors start ∧
    ([complete],false) ≠ (instanceAtSize 2 (by decide)).source.successors complete := by
  rw [← allOutcomes,← allOutcomes]
  exact ⟨of_decide_eq_true (by kernel_rfl),of_decide_eq_true (by kernel_rfl)⟩

#print axioms stalledCase
#print axioms redirectCase
run_cmd audit ``unchanged
run_cmd audit ``stalledCase
run_cmd audit ``redirectCase
run_cmd audit ``orderAndCount
end F0029.Induction.Run.Sample
