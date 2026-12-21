import B1RowLayout

namespace B1.V1.RowAdapter
open Surface F0029 RustSearch Receiver SetupProof Pipeline.Lowering

variable {h : Header} {p : SpockIR.Program} {cs : Columns} {fs : List SpockIR.Field}
  {x : SpockIR.Val} {xs : List SpockIR.Val}

private theorem scalar {c : Column} {t : SpockIR.TyId}
    (sort : compatible c p.tys[t]? = true) (typed : VT p t x) :
    ∃ v, Same c.kind v (bk p x) ∧ fieldValue p x = some v := by
  unfold compatible at sort
  split at sort <;> try contradiction
  · next k ty =>
      rw [k]
      cases x <;> simp [VT,IsInt,ty] at typed
      exact ⟨_,.flag _,rfl⟩
  · next k ty =>
      rw [k]
      cases x <;> simp [VT,IsInt,ty] at typed
      exact ⟨_,.int _,rfl⟩
  · next _ _ k ty =>
      rw [k]
      cases x <;> simp [VT,IsInt,ty] at typed
      exact ⟨_,.int _,rfl⟩

-- Lockstep, including both list ends. The two projections share the
-- same finite index even for adjacent fields of the same scalar type.
private theorem assemble (ok : fields p cs fs = true) (typed : VTL p (fs.map (·.ty)) xs) :
    ∃ r : State cs, Receiver.Matches r ∧ fs.length = xs.length ∧
      xs.map (bk p) = List.ofFn (fun i => (r i).2) ∧
      xs.mapM (fieldValue p) = some (List.ofFn fun i => (r i).1) := by
  induction cs generalizing fs xs with
  | nil =>
    cases fs with
    | nil =>
      cases xs with
      | nil => exact ⟨fun i => Fin.elim0 i,fun i => Fin.elim0 i,rfl,rfl,rfl⟩
      | cons => contradiction
    | cons => contradiction
  | cons c cs ih =>
    cases fs with
    | nil => contradiction
    | cons f fs =>
      cases xs with
      | nil => contradiction
      | cons x xs =>
        simp only [fields,Bool.and_eq_true] at ok
        rw [List.map_cons,VTL] at typed
        obtain ⟨v,same,src⟩ := scalar ok.1.2 typed.1
        obtain ⟨r,valid,len,core,source⟩ := ih ok.2 typed.2
        let row : State (c :: cs) := Fin.cases (motive := fun _ => SourceSem.Val × TypedTLA.Val)
          (v,bk p x) r
        refine ⟨row,?_,congrArg Nat.succ len,?_,?_⟩
        · intro i
          cases i using Fin.cases with
          | zero => exact same
          | succ i => exact valid i
        · simp only [List.map_cons,core,List.length_cons,List.ofFn_succ]
          rfl
        · simp only [List.mapM_cons,src,source,List.length_cons,List.ofFn_succ]
          rfl

private theorem structRow (l : Layout h p fs) (typed : VT p (stateTy p) x) :
    ∃ vs, x = .struct p.state vs ∧ VTL p (fs.map (·.ty)) vs := by
  cases x <;> simp [VT,IsInt,l.state,kindOf] at typed <;>
    obtain ⟨rfl,rest⟩ := typed <;> simp [l.owner] at rest
  exact ⟨_,rfl,rest⟩

-- The two tuple builders differ on []; singleton and longer spines
-- agree without a synthetic unit component.
private theorem packedValue {vs : List TypedTLA.Val} (ne : vs ≠ []) :
    tuple .pair (.bool false) vs = Pipeline.Surface.tupV vs := by
  induction vs with
  | nil => contradiction
  | cons v vs ih =>
    cases vs with
    | nil => rfl
    | cons w ws => exact congrArg (TypedTLA.Val.pair v) (ih (by simp))

theorem rowLink (shape : layout h p = true) (typed : vtB p (stateTy p) x = true) :
    Violation.RowLink h p x := by
  obtain ⟨fs,l⟩ := layout_ok shape
  obtain ⟨vs,rfl,types⟩ := structRow l (vt_of x typed)
  obtain ⟨r,same,len,core,source⟩ := assemble l.checked types
  refine ⟨r,same,?_,?_⟩
  · rw [value,← core,bk,bkL_eq_map]
    apply packedValue
    intro emp
    have nil := List.map_eq_nil_iff.mp emp
    exact l.nonempty (List.eq_nil_of_length_eq_zero (len.trans (by rw [nil]; rfl)))
  · simp [sourceState,guard,l.owner,len,source,Receiver.record,l.names]

#print axioms rowLink
end B1.V1.RowAdapter
