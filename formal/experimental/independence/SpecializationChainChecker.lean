import SpecializationChainJoin

namespace Independence.Chain
open Surface Check Body

set_option maxHeartbeats 1800000
set_option maxRecDepth 8192
set_option pp.maxSteps 250

private theorem slots (vs : List V) :
    ((vs.map some).toArray.toList.filterMap id) = vs := by simp

/-- Connect the scanner, guard loop, join and suffix recorder directly to
the checker equation. The first-arm probe runs even for a known destination. -/
theorem flattened {last e : Expr} {a : Arm} {rest : List Arm} {first final t : Ty}
    {more : List Ty} {n : Nat} {k : String} {Γ : Scopes} {s u z : St}
    (term : End last e) (room : rest.length + 2 ≤ checkDepth)
    (test : Bool) (probe : (needsContext a.body).run s = .ok (test,s))
    (arms : Runs n t (a :: rest) ((first :: more).map value) s u)
    (fin : (exprAt n e (some t)).run u = .ok (value final,live k Γ z))
    (join : joined first more final = t) :
    (ifExprAt (n+1) (chain (a :: rest) last) (some t)).run s =
      .ok (value t,live k Γ (run k z (suffixes (rest.map Arm.span) t))) := by
  have step := scan term a rest (checkDepth-1) (by omega)
  rw [decide_eq_true (show rest.length < checkDepth-1 by omega)] at step
  rw [ifExprAt.eq_def]
  dsimp only
  refine afterPure step ?_
  dsimp only [scanned]
  rw [ite_eq_left rfl]
  refine afterRun probe ?_
  rw [ite_eq_right (by simp)]
  refine afterRun arms.checked ?_
  refine afterRun (v := value final) (z := live k Γ z) ?_ ?_
  · cases term <;> exact fin
  dsimp only
  rw [slots]
  refine afterPure (joinLoop _ _) ?_
  have joinedAll : ((List.map value (first :: more)) ++ [value final]).foldl promote
      (List.map value (first :: more)).head!.ty = t := join
  rw [joinedAll]
  refine afterRun (v := live k Γ z) (z := live k Γ z) rfl ?_
  rw [ite_eq_left (show (live k Γ z).record = true from rfl)]
  refine afterRun (recordAll (rest.map Arm.span) t k Γ z) ?_
  rfl

end Independence.Chain
