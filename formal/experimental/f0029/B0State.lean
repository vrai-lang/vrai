import B0Tables

namespace F0029.B0
open Surface Pipeline.Surface
set_option Elab.async false

def boolTuple (n : Nat) := Front.tupTy (List.replicate n .bool)

theorem shape_core (n : Nat) : (shape n).core = boolTuple n := by
  match n with
  | 0 | 1 => rfl
  | n+2 =>
    rw [shape,Machine.Shape.core,shape_core (n+1)]
    rfl

theorem OriginAgreement.layout {g m q} {src : Machine.Source g m} (h : OriginAgreement q src) :
    src.plan.state.core = boolTuple q.program.fields.length := by
  obtain ⟨ms,a,b,eq,_⟩ := h.resolved
  rw [h.fields,eq]
  exact shape_core _

theorem layout_budget {q} (h : Within language q) : q.program.fields.length + 2 ≤ Front.layDepth :=
  h _ (List.mem_cons_self ..) _ rfl

private theorem lay_all (st : Check.St) (n d : Nat) (enough : n + 1 ≤ d) :
    Front.layAll st d (List.replicate n .bool) = some (List.replicate n .bool) := by
  induction n generalizing d with
  | zero => cases d with
    | zero => omega
    | succ d => rfl
  | succ n ih =>
    obtain ⟨d,rfl⟩ : ∃ k, d = k + 1 + 1 := ⟨d-2,by omega⟩
    rw [List.replicate_succ,Front.layAll,Front.lay,ih _ (by omega)]
    rfl

theorem columns_lay (s : Source) (st : Check.St)
    (slot : st.types[0]? = some ⟨s.record.name.text,.struct (columnsOf s)⟩)
    (plain : st.opaqueTys.contains 0 = false)
    (enough : s.fs.length + 2 ≤ Front.layDepth) :
    Front.lay st Front.layDepth (.def_ 0) = some (boolTuple s.fs.length) := by
  have ts : (columnsOf s).map (·.ty) = List.replicate s.fs.length .bool := by
    simp [columnsOf,Source.fs,List.map_const',Function.comp_def]
  rw [show Front.layDepth = 999 + 1 from rfl,Front.lay,plain,slot]
  simp only [Bool.false_eq_true,↓reduceIte,Option.bind_eq_bind,Option.bind_some,ts]
  change s.fs.length + 2 ≤ 1000 at enough
  rw [lay_all _ _ _ (by omega)]
  rfl

theorem table_layout {g : Graph} {m : String} {q : Reading} (spec : SpecB0 g m q)
    (bound : Within language q) (plain : Plain g m) (record : Bool) :
    let last := tableState g q.source record
    Family.Decl.Tables (namesOf q.source) 0 (methodsOf q.source) (start g q.source record) last ∧
    Front.lay last Front.layDepth (.def_ 0) = some (boolTuple q.program.fields.length) := by
  obtain ⟨rs,decls,h⟩ := spec.1
  obtain ⟨c,origin,_⟩ := source_has_checked spec bound
  refine ⟨(declared decls).tables plain h record,?_⟩
  have room := layout_budget bound
  rw [origin.fields] at room ⊢
  apply columns_lay _ _ _ _ room <;> rw [table_frame] <;> rfl

run_cmd Induction.audit ``table_layout
#print axioms table_layout
end F0029.B0
