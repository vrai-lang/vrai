import B0Record

namespace F0029.B0
open Surface Pipeline.Surface
set_option Elab.async false

theorem map_ok {xs : List α} {f : α → Tr.E β} {g : α → β}
    (h : ∀ x ∈ xs, f x = .ok (g x)) : xs.mapM f = .ok (xs.map g) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨head,tail⟩ := List.forall_mem_cons.mp h
    rw [List.mapM_cons,head]
    change (do let ys ← xs.mapM f; pure (g x :: ys)) = _
    rw [ih tail]; rfl

theorem boolean_fields (cx : Tr.Cx) (cs : List Front.CTy) (v : Tr.SOpen .empty)
    (all : ∀ c ∈ cs, c = .bool) :
    cs.mapM cx.lay = .ok (cs.map fun _ => .bool) ∧
    ∀ ts, (cs.zipIdx.mapM fun p : Front.CTy × Nat => Tr.tyOk cx 0 399 p.1 (Tr.fieldS ts p.2 v)) =
      .ok (cs.zipIdx.map fun _ => none) := by
  constructor
  · apply map_ok
    intro c mem
    rw [all c mem]; rfl
  · intro ts
    apply map_ok
    rintro ⟨c,i⟩ mem
    rw [all c (by rw [(List.mem_zipIdx mem).2.2]; exact List.getElem_mem _)]; rfl

variable {g : Graph} {q : Reading} {st : Check.St}

theorem Recorded.typeOk (a : Recorded g q st) (S) :
    Tr.typeOkOf st (.def_ 0) S 0 = .ok none := by
  let cx : Tr.Cx := { st, unit := 0, fn := "type_ok" }
  let v : Tr.SOpen .empty := fun _ => Tr.Tm.var "self"
  have slot : cx.st.types[0]? = some ⟨q.source.record.name.text,.struct (columnsOf q.source)⟩ := by
    change st.types[0]? = _; rw [a.types,table_frame]; rfl
  have unit : cx.st.typeUnits[0]? = some 0 := by
    change st.typeUnits[0]? = _; rw [a.units,table_frame]; rfl
  have empty : cx.st.opaqueTys.contains 0 = false := by
    change st.opaqueTys.contains 0 = _; rw [a.opaqueTypes,table_frame]; rfl
  have none : Tr.tyOk cx 0 400 (.def_ 0) v = .ok none := by
    rw [Tr.tyOk]
    simp only [show Tr.natNested (.def_ 0) = false by rfl,empty,slot,unit,
      show (0 != 0) = false from rfl,Bool.false_eq_true,↓reduceIte]
    obtain ⟨layout,types⟩ := boolean_fields cx ((columnsOf q.source).map (·.ty)) v (by simp [columnsOf])
    rw [layout]
    simp only [types,Bind.bind,Except.bind,List.map_const',List.filterMap_replicate,id_eq]
    rfl
  simp only [Tr.typeOkOf]
  erw [none]; rfl

end F0029.B0
