import B0V1Translation

namespace F0029.B0.V1
open Surface Surface.Check

/-- The ordinary checker still runs. Its recursion pass is the identity
    when the final reference map is empty, for every callable order. -/
theorem noCalls (st : St) (h : st.refs = {}) :
    Check.markRecursion.run st = .ok ((),st) := by
  unfold Check.markRecursion
  rw [StateT.run_bind, StateT.run_get, pure_bind, StateT.run_bind]
  generalize stepEq : (fun (p : String × Callable) (_ : PUnit) => _) = step
  have visit (a : String) (c : Callable) :
      (step (a,c) .unit).run st = .ok (.yield .unit,st) := by
    rw [← stepEq]
    cases c with
    | fn | formula => rfl
    | action =>
      dsimp only
      simp only [h,Std.HashMap.getD_empty]
      erw [Std.Legacy.Range.forIn_eq_forIn_range']
      have size : ([:checkDepth] : Std.Legacy.Range).size = checkDepth := by decide
      rw [size]
      unfold checkDepth
      rw [List.range'_succ,List.forIn_cons,StateT.run_bind]
      rfl
  have loop (xs : List (String × Callable)) :
      (forIn xs PUnit.unit step).run st = .ok (.unit,st) := by
    induction xs with
    | nil => rfl
    | cons head tail ih =>
      obtain ⟨a,c⟩ := head
      rw [List.forIn_cons,StateT.run_bind,visit]
      exact ih
  rw [loop]
  rfl

def plainB (g : Graph) (m : String) : Bool :=
  (checkModel g m false).toOption.isSome

theorem plainB_iff {g m} : plainB g m = true ↔ ordinary g m := by
  unfold plainB ordinary
  cases checkModel g m false <;> simp [Except.toOption]

end F0029.B0.V1
