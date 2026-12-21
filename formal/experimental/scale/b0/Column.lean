/- For the disposable B0 build only. Keep Fin.cases as the logical
   definition. The interpreter otherwise runs the Fin.induction prefix
   even though the step ignores its induction hypothesis. A chain of
   table entries repeats that prefix recursively. -/
namespace F0029.B0.Scale

def column {α : Type} {n : Nat} (first : α) (rest : Fin n → α) : Fin (n + 1) → α :=
  Fin.cases first rest

private def lookup {α : Type} {n : Nat} (first : α) (rest : Fin n → α) : Fin (n + 1) → α
  | ⟨0, _⟩ => first
  | ⟨j + 1, h⟩ => rest ⟨j, Nat.lt_of_succ_lt_succ h⟩

@[csimp] theorem column_eq : @column = @lookup := by
  funext α n first rest i
  refine Fin.cases ?_ (fun j => ?_) i <;> rfl

#print axioms column_eq
end F0029.B0.Scale
