import Surface.Check.Model

namespace B1Feas
open Surface Surface.Check

abbrev Refs := Std.HashMap String (List String)

-- A sufficient certificate. The terminal empty pop costs one round.
def finish (r : String → List String) (root : String) :
    Nat → List String → List String → Option (List String)
  | 0, _, _ => none
  | _+1, seen, [] => some seen
  | k+1, seen, n :: todo =>
    if n == root then none
    else if !seen.contains n then finish r root k (n :: seen) (r n ++ todo)
    else finish r root k seen todo

-- Quantifying over all keys avoids reducing the opaque hash function.
-- This is stronger than checking only action keys, as intended for a DAG.
def Clear (r : Refs) : Prop :=
  ∀ a, (finish (fun n => r.getD n []) a checkDepth [] (r.getD a [])).isSome = true

theorem worklist (s : St) (h : Clear s.refs) :
    Check.markRecursion.run s = .ok ((),s) := by
  unfold Check.markRecursion
  rw [StateT.run_bind,StateT.run_get,pure_bind,StateT.run_bind]
  generalize stepEq : (fun (p : String × Callable) (_ : PUnit) => _) = step
  have visit (a : String) (c : Callable) :
      (step (a,c) .unit).run s = .ok (.yield .unit,s) := by
    rw [← stepEq]
    cases c with
    | fn | formula => rfl
    | action =>
      dsimp only
      erw [Std.Legacy.Range.forIn_eq_forIn_range']
      have size : ([:checkDepth] : Std.Legacy.Range).size = checkDepth := by decide
      rw [size,StateT.run_bind]
      generalize popEq : (fun (_ : Nat) (_ : List String × List String × Bool) => _) = pop
      have run (k i : Nat) (seen todo final : List String)
          (ok : finish (fun n => s.refs.getD n []) a k seen todo = some final) :
          (forIn (List.range' i k 1) (seen,todo,false) pop).run s =
            .ok ((final,[],true),s) := by
        induction k generalizing i seen todo with
        | zero => contradiction
        | succ k ih =>
          rw [List.range'_succ,List.forIn_cons,StateT.run_bind]
          cases todo with
          | nil =>
            cases Option.some.inj ok
            rw [← popEq]
            rfl
          | cons n todo =>
            rw [finish] at ok
            split at ok
            · contradiction
            next ne =>
              split at ok
              · next fresh =>
                have head : (pop i (seen,n::todo,false)).run s =
                    .ok (.yield (n::seen,s.refs.getD n [] ++ todo,false),s) := by
                  rw [← popEq]
                  simp only [ne,fresh,↓reduceIte]
                  rfl
                rw [head]
                exact ih (i+1) _ _ ok
              · next old =>
                have head : (pop i (seen,n::todo,false)).run s =
                    .ok (.yield (seen,todo,false),s) := by
                  rw [← popEq]
                  simp only [ne,old]
                  rfl
                rw [head]
                exact ih (i+1) _ _ ok
      obtain ⟨final,hf⟩ := Option.isSome_iff_exists.mp (h a)
      erw [run checkDepth 0 [] _ final hf]
      rfl
  have loop (xs : List (String × Callable)) :
      (forIn xs PUnit.unit step).run s = .ok (.unit,s) := by
    induction xs with
    | nil => rfl
    | cons head tail ih =>
      obtain ⟨a,c⟩ := head
      rw [List.forIn_cons,StateT.run_bind,visit]
      exact ih
  rw [loop]
  rfl

#print axioms worklist
end B1Feas
