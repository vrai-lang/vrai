import SpecializationChainArms

/-! The production fold starts at the first arm and includes the final
else. All the suffix writes receive that one result, in source order. -/
namespace Independence.Chain
open Surface Check Body

def promote (t : Ty) (v : V) : Ty :=
  if v.ty != t && isInt t && isInt v.ty then .int else t

def value (t : Ty) : V := {ty := t}

def joined (first : Ty) (rest : List Ty) (last : Ty) :=
  (((first :: rest).map value) ++ [value last]).foldl promote first

theorem joinLoop (vs : List V) (t : Ty) :
    forIn (m := M) vs t (fun v u =>
      if v.ty != u && isInt u && isInt v.ty then pure (.yield .int)
      else pure (.yield u)) = pure (vs.foldl promote t) := by
  induction vs generalizing t with
  | nil => simp
  | cons v vs ih =>
    rw [List.forIn_cons,List.foldl_cons]
    unfold promote
    split <;> rw [pure_bind] <;> exact ih _

def suffixes (spans : List Span) (t : Ty) : List Event :=
  spans.map fun sp => .suffix sp t

def recordStep (t : Ty) (sp : Span) (_ : PUnit) : M (ForInStep PUnit) := do
  modify fun s => s.recordSuffix sp t
  return .yield ()

theorem recordAll (spans : List Span) (t : Ty) (k : String) (Γ : Scopes) (s : St) :
    (forIn spans.toArray PUnit.unit (recordStep t)).run (live k Γ s) =
      .ok (PUnit.unit,live k Γ (run k s (suffixes spans t))) := by
  rw [← Array.forIn_toList,List.toList_toArray]
  induction spans generalizing s with
  | nil => rfl
  | cons sp spans ih =>
    rw [List.forIn_cons]
    have step : (recordStep t sp PUnit.unit).run (live k Γ s) =
        .ok (.yield PUnit.unit,live k Γ (stamp k sp t s)) := by
      rw [← stampLive]
      rfl
    refine afterRun step ?_
    exact ih _

end Independence.Chain
