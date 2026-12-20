import B0BodyPass

namespace F0029.B0
open Surface Surface.Check
set_option Elab.async false

open Pipeline.Surface Pipeline.Surface.Tr
open TypedTLA (TyEnv ValEnv Val evalM evalActionM)

variable {Γ : TyEnv} {n : Nat} {fs : List Ident} {cx : Cx} {d : Nat} {e : Surface.Expr}

theorem bool_index (nd : (fs.map Ident.text).Nodup) {name i}
    (pos : position fs name = some i) :
    (boolFields fs).findIdx? (·.name == name) = some i.val := by
  rw [boolFields,List.findIdx?_map,List.findIdx?_eq_some_iff_getElem]
  refine ⟨i.isLt,beq_iff_eq.mpr (position_name pos),?_⟩
  intro j lt eq
  have h : (fs[j]).text = name := eq_of_beq eq
  exact Nat.ne_of_lt lt (nd.eq_of_getElem_eq (i := j) (j := i.val)
    (by simp; omega) (by simp) (by simpa using h.trans (position_name pos).symm))

theorem encode_pair (σ : State (n+2)) :
    encode σ = .pair (.bool (σ 0)) (encode (fun i : Fin (n+1) => σ i.succ)) := by
  rw [encode,List.ofFn_succ,List.map_cons,encode,List.ofFn_succ]
  rfl

/-- The last projection consumes the value itself when only one field remains. -/
theorem project_bool (i : Fin n) (x : Tm .empty Γ (boolTuple n)) :
    ∃ y : Tm .empty Γ .bool,
      Tm.field (List.replicate n .bool) i x = .ok ⟨.bool,y⟩ ∧
      ∀ ρ σ, evalM elabCfg .empty ρ x.e = .ok (encode (n := n) σ) →
        evalM elabCfg .empty ρ y.e = .ok (.bool (σ i)) := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    cases n with
    | zero =>
      have eq : i = 0 := Fin.ext (by omega)
      subst i
      refine ⟨x,rfl,?_⟩
      intro ρ σ ok
      rw [ok,encode,List.ofFn_succ]; rfl
    | succ n =>
      refine Fin.cases ?_ (fun j => ?_) i
      · refine ⟨Tm.fst x,rfl,?_⟩
        intro ρ σ ok
        change evalM elabCfg .empty ρ (.fst x.e) = _
        rw [evalM,ok,encode_pair]
      · obtain ⟨y,run,ev⟩ := ih j (Tm.snd x)
        refine ⟨y,?_,?_⟩
        · simp only [List.replicate_succ,Fin.val_succ,Tm.field]
          exact run
        · intro ρ σ ok
          apply ev ρ (fun z => σ z.succ)
          change evalM elabCfg .empty ρ (.snd x.e) = _
          rw [evalM,ok,encode_pair]

theorem at_same {τ} (t : Tm .empty Γ τ) (what) : t.at? τ what = .ok t := by
  rw [Tm.at?,dite_eq_left rfl]; rfl

theorem as_bool {v : Tm .empty Γ .bool}
    (h : tr d .empty Γ cx e = .ok ⟨.bool,v⟩) :
    trAt (d+1) .empty Γ cx .bool e = .ok v := by
  rw [trAt] <;> try solve | simp
  simp only [h,Bind.bind,Except.bind,STm.at,at_same]

theorem as_self {sp} {v : Tm .empty Γ (boolTuple n)}
    (h : tr d .empty Γ cx (.mk .selfValue sp) = .ok ⟨_,v⟩) :
    trAt (d+1) .empty Γ cx (boolTuple n) (.mk .selfValue sp) = .ok v := by
  rw [trAt] <;> try solve | simp
  simp only [h,Bind.bind,Except.bind,STm.at,at_same]

structure TranslationContext (fs : List Ident) (cx : Cx) : Prop where
  distinct : (fs.map Ident.text).Nodup
  wants : ∀ p, cx.wantAtRec cx.unit p = none
  fields : ∃ owner, cx.st.types[0]? = some ⟨owner,.struct (boolFields fs)⟩
  opaqueTypes : cx.st.opaqueTys = []
  layout : cx.lay (.def_ 0) = .ok (boolTuple fs.length)

def TypesAt (cx : Cx) (xs : List Span) : Prop :=
  ∀ p ∈ xs, cx.checkTy p = .ok (.def_ 0)

theorem lay_fields (cx : Cx) (fs : List Ident) :
    (boolFields fs).mapM (fun f => cx.lay f.ty) =
      .ok (List.replicate fs.length .bool) := by
  induction fs with
  | nil => rfl
  | cons f fs ih =>
    have atom : cx.lay .bool = .ok .bool := rfl
    change (Check.Field.mk f.text .bool :: boolFields fs).mapM _ = _
    rw [List.mapM_cons,atom,ih,List.length_cons,List.replicate_succ]; rfl

def HasInput (Γ : TyEnv) (cx : Cx) (n : Nat) : Prop :=
  Γ "self" = some (boolTuple n) ∧ cx.self = some "self"

theorem self_tr (h : TranslationContext fs cx) (has : HasInput Γ cx fs.length)
    (r : Span) (d : Nat) :
    tr (d+1) .empty Γ cx (.mk .selfValue r) =
      .ok ⟨boolTuple fs.length,⟨.var "self",.var has.1⟩⟩ := by
  rw [tr]
  simp only [h.wants,has.2,Tm.var]
  split <;> rename_i eq <;> rw [has.1] at eq <;> cases eq
  rfl

theorem field_tr (h : TranslationContext fs cx) (has : HasInput Γ cx fs.length)
    {i} {f : Ident} (pos : position fs f.text = some i)
    (r s : Span) (ty : cx.checkTy r = .ok (.def_ 0)) (d : Nat) :
    ∃ v : Tm .empty Γ .bool, tr (d+3) .empty Γ cx (.mk (.field (.mk .selfValue r) f) s) =
      .ok ⟨.bool,v⟩ ∧ ∀ (σ : State fs.length) ρ, ρ "self" = some (encode σ) →
        evalM elabCfg .empty ρ v.e = .ok (.bool (σ i)) := by
  obtain ⟨t,field,ev⟩ := project_bool (Γ := Γ) i ⟨.var "self",.var has.1⟩
  refine ⟨t,?_,?_⟩
  · have base := as_self (self_tr h has r d)
    obtain ⟨name,defn⟩ := h.fields
    have cols : cx.structFields (.def_ 0) = .ok (boolFields fs) := by
      rw [Cx.structFields,defn]; rfl
    have clear : readsHandler cx (.def_ 0) = .ok () := by
      rw [readsHandler,h.opaqueTypes]; rfl
    rw [tr]
    simp only [h.wants,Surface.Expr.sp,ty,Bind.bind,Except.bind,clear,cols,lay_fields,
      bool_index h.distinct pos]
    unfold boolTuple at base
    rw [base]
    exact field
  · intro σ ρ env
    apply ev ρ σ
    change evalM elabCfg .empty ρ (.var "self") = _
    rw [evalM,env]

end F0029.B0
