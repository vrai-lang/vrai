import SpecializationGeneralRegistry

/-! Resolution before the allocation cache is consulted. -/
namespace Independence.General
open Surface Check Selector F0029.Raw.Provider.Controls


set_option maxHeartbeats 1800000
set_option maxRecDepth 8192
set_option pp.maxSteps 300

variable {c : Catalog} {s : St} {r : Spec}

/-- The name lookups used to resolve one of the seven ground types.
Empty substitutions and T,U substitutions both satisfy the last clause. -/
structure Builtins (s : St) : Prop where
  structs : ∀ x ∈ implBuiltins, s.genericStructs.contains (s.units[s.cur]!.pre ++ x) = false
  types : ∀ x ∈ implBuiltins, s.genericTypes.contains (s.units[s.cur]!.pre ++ x) = false
  subst : ∀ x ∈ implBuiltins, s.tySubst.lookup x = none

structure Registry (c : Catalog) (s : St) : Prop where
  units : s.units = c.units
  structs : s.genericStructs = c.register structureAt c.count
  methods : s.genericImpls = c.register implAt c.count
  types : s.genericTypes = ∅

theorem Registry.builtins (reg : Registry c s) (well : c.Well) (hi : s.cur < c.count)
    (sub : ∀ x ∈ implBuiltins, s.tySubst.lookup x = none) : Builtins s := by
  refine ⟨?_,?_,sub⟩
  · intro x hx
    rw [reg.structs,reg.units,c.unitAt hi]
    exact missing (absent _ (fun j hj => well.reserved _ hi _ hj x hx))
  · intro x _
    rw [reg.types]
    simp

theorem Spec.disjoint (r : Spec) (x : String) (hx : x ∈ implBuiltins) :
    r.sub.lookup x = none := by
  simp [implBuiltins] at hx
  rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> unfold sub <;> cases r.tag <;> rfl

private theorem headCons {α} [Inhabited α] (a : α) (l : List α) :
    (a :: l).head! = a := rfl

theorem lookupT (sub : s.tySubst = r.sub) (d : Nat) :
    (tyAt (d+1) (F0029.Raw.Provider.Controls.ty "T")).run s = .ok (r.arg.type,s) := by
  rw [tyAt.eq_def]
  simp only [F0029.Raw.Provider.Controls.ty,scopedPath,scopedPath.go,List.length_cons,List.length_nil,headCons,
    bne_self_eq_false,beq_self_eq_true,List.isEmpty_nil,Bool.true_and,
    ↓reduceIte,Bool.false_eq_true,ident,StateT.run_bind,StateT.run_get,
    StateT.run_pure,pure_bind,sub,Spec.sub]
  rfl

theorem Builtins.ground (h : Builtins s) (a : Selector.Arg) (d : Nat) :
    (tyAt (d+2) a.raw).run s = .ok (a.type,s) := by
  have bvBool : bvType? "Bool" = none := by decide +kernel
  have bvNat : bvType? "Nat" = none := by decide +kernel
  have bvInt : bvType? "Int" = none := by decide +kernel
  have bvSeq : bvType? "Seq" = none := by decide +kernel
  have bvSet : bvType? "Set" = none := by decide +kernel
  cases a <;> rw [tyAt.eq_def] <;>
    simp only [Arg.raw,F0029.Raw.Provider.Controls.ty,Cases.container,scopedPath,scopedPath.go,
      List.length_cons,List.length_nil,headCons,bne_self_eq_false,beq_self_eq_true,
      List.isEmpty_nil,List.isEmpty_cons,Bool.true_and,↓reduceIte,Bool.false_eq_true,ident,
      StateT.run_bind,StateT.run_get,StateT.run_pure,pure_bind,Bool.false_or,
      Bool.and_false,Bool.false_and,show ("Seq" == "Result") = false by rfl,
      show ("Set" == "Result") = false by rfl,bvBool,bvInt,bvNat,bvSeq,bvSet,
      h.structs "Bool" (by decide),h.types "Bool" (by decide),h.subst "Bool" (by decide),
      h.structs "Nat" (by decide),h.types "Nat" (by decide),h.subst "Nat" (by decide),
      h.structs "Int" (by decide),h.types "Int" (by decide),h.subst "Int" (by decide),
      h.structs "Seq" (by decide),h.types "Seq" (by decide),
      h.structs "Set" (by decide),h.types "Set" (by decide)] <;> try rfl
  all_goals
    rw [tyAt.eq_def]
    simp only [scopedPath,scopedPath.go,List.length_cons,List.length_nil,headCons,
      bne_self_eq_false,beq_self_eq_true,List.isEmpty_nil,Bool.true_and,↓reduceIte,
      Bool.false_eq_true,StateT.run_bind,StateT.run_get,StateT.run_pure,pure_bind,
      Bool.false_or,bvNat,bvInt,
      h.structs "Nat" (by decide),h.types "Nat" (by decide),h.subst "Nat" (by decide),
      h.structs "Int" (by decide),h.types "Int" (by decide),h.subst "Int" (by decide)]
    rfl

end Independence.General
