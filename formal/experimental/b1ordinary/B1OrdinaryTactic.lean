import B1Work

/-! Discharge ordinary acceptance on a quoted source graph and selector.
    Keep the proof independent of the graph reader, packet and result arm. -/
namespace B1.OrdinaryProof
open Surface Surface.Check B1Feas

theorem success {g : Graph} {m : String}
    (ok : (checkModel g m false).toOption.isSome = true) :
    ∃ st, checkModel g m false = .ok st := by
  cases h : checkModel g m false with
  | ok st => exact ⟨st,rfl⟩
  | error _ => rw [h] at ok; contradiction

-- The checker builds refs itself. Leave its order-dependent traversal opaque
-- and use the worklist theorem on exactly the state at that call site.
theorem mark (s : St) (h : Clear s.refs) :
    Check.markRecursion s = .ok ((),s) := worklist s h

theorem boolFn (body : Block) : fnBlock body .bool = block body (some .bool) := rfl
theorem intFn (body : Block) : fnBlock body .int = block body (some .int) := rfl

attribute [scoped cbv_opaque] String.hash Std.HashMap.toList markRecursion
attribute [scoped cbv_eval] boolFn intFn exprBodyAt.eq_def binaryAt.eq_def defaultBinaryAt.eq_def
  pairAt.eq_def pairRhsAt.eq_def binaryValuesAt.eq_def methodExprAt.eq_def
  bindersAt.eq_def blockAt.eq_def stepAt.eq_def stepBranchAt.eq_def mapOfAt.eq_def
  callExprAt.eq_def actionCallAt.eq_def callArgsAt.eq_def stepBlockAt.eq_def stepStmtAt.eq_def

-- Split only on keys present in the original insertions. For every other
-- key the initial worklist is empty. Duplicate pops still consume fuel.
scoped macro "b1_ordinary" : tactic => `(tactic| (
  apply success
  conv => cbv
  rw [mark _ (by
    dsimp only
    intro a
    simp only [Std.HashMap.getD_insert, Std.HashMap.getD_emptyWithCapacity, beq_iff_eq]
    repeat' first | rfl | (subst a; decide +kernel) | split)]
  rfl))

end B1.OrdinaryProof
