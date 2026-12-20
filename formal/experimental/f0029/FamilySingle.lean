import FamilyInitialPair
import FamilyRanges

namespace F0029.Family.Decl
open _root_.Surface Pipeline.Surface Pipeline.Surface.Tr TypedTLA

set_option maxRecDepth 32768
set_option maxHeartbeats 450000
set_option Elab.async false

section
variable {cx : Cx} {u d i : Nat} {name : String}

theorem four_range {cs}
    (visible : cx.st.opaqueTys.contains i = false)
    (decl : cx.st.types[i]? = some ⟨name,.variant cs⟩)
    (shape : ∃ a b c e, cs = [a,b,c,e] ∧ a.fields = [] ∧ b.fields = [] ∧ c.fields = [] ∧ e.fields = []) :
    NoRange cx u (d+1) (.def_ i) := by
  obtain ⟨a,b,c,e,rfl,ha,hb,hc,he⟩ := shape
  intro v
  rw [tyOk.eq_def]
  simp only [natNested,visible,decl,Bool.false_eq_true,↓reduceIte,Cx.payloadTys,Cx.ctors,
    List.map_cons,List.map_nil,ha,hb,hc,he,List.mapM_cons,List.mapM_nil]
  rfl

theorem single_range {fs a x}
    (visible : cx.st.opaqueTys.contains i = false)
    (decl : cx.st.types[i]? = some ⟨name,.struct fs⟩)
    (unit : cx.st.typeUnits[i]? = some u)
    (fields : fs.map (·.ty) = [a])
    (first : cx.lay a = .ok x)
    (left : NoRange cx u d a) :
    NoRange cx u (d+1) (.def_ i) := by
  intro v
  rw [tyOk.eq_def]
  unfold NoRange at left
  simp only [natNested,visible,decl,unit,bne_self_eq_false,Bool.false_eq_true,↓reduceIte,
    fields,List.mapM_cons,List.mapM_nil,first,List.zipIdx_cons,List.zipIdx_nil,
    left,Bind.bind,Except.bind,pure,Except.pure]
  rfl

end

variable {cx : Cx} {t : Check.St} {a : Notes}
variable {Φ : FnTyEnv} {Γ : TyEnv} {d : Nat} {p : Span}

theorem four_tag {x : Ident} {i id name cs q} {v : Tm Φ Γ (.sum .bool (.sum .bool (.sum .bool .bool)))}
    (r : Recorded cx t a) (eq : a.res (slot q) = some (.ctor (.def_ id) i))
    (tags : t.types[id]? = some ⟨name,.variant cs⟩)
    (empty : cs.map (fun k => k.fields.map (·.ty)) = [[],[],[],[]])
    (inj : nullary [.bool,.bool,.bool,.bool] i = .ok v) :
    Term cx (d+2) (localExpr x q p) v := by
  unfold Term localExpr
  rw [tr.eq_def]
  simp only [r.no]
  rw [trPath.eq_def]
  have payload : cx.payloadTys (.def_ id) = .ok [.bool,.bool,.bool,.bool] := by
    simp only [Cx.payloadTys,Cx.ctors,r.tables.types,tags,empty]
    rfl
  simp only [Cx.res,r.use eq,Bind.bind,Except.bind,pure,Except.pure,payload,inj]
  rfl

section
variable {Φ : FnTyEnv} {Γ : TyEnv} {cx : Cx} {d : Nat}
variable {u : TypedTLA.Ty} {x : Tm Φ Γ u}

theorem write_single {fs : List Check.Field} {f : Check.Field} {given : List (Ident × Option SExpr)}
    {i l} (base : Option (Tm Φ Γ (Front.tupTy [u])))
    (one : fs = [f])
    (left : given.find? (·.1.text == f.name) = some (i,some l))
    (first : trDest d Φ Γ cx f.ty u l = .ok x) :
    trFields (d+1) Φ Γ cx fs [u] given (base) = .ok [⟨u,x⟩] := by
  rw [trFields.eq_def,one]
  simp only [List.zip_cons_cons,List.zip_nil_right,List.zipIdx_cons,List.zipIdx_nil,
    List.mapM_cons,List.mapM_nil,left,first]
  rfl

theorem update_single {id t a fs name p q z given} {i : Ident} {var : TypedTLA.Var}
    (r : Recorded cx t a)
    (ty : a.ty (slot p) = some (.def_ id))
    (lay : Front.lay t Front.layDepth (.def_ id) = some u)
    (fields : t.types[id]? = some ⟨name,.struct fs⟩)
    (layout : fs.mapM (fun fd => cx.lay fd.ty) = .ok [u])
    (nb : notBits u = true) (bound : Γ var = some u)
    (self : cx.self = some var)
    (values : trFields (d+2) Φ Γ cx fs [u] given (some (variableAt bound)) =
      .ok [⟨u,x⟩]) :
    Term cx (d+3) (.mk (.struct ⟨[i],z⟩ [] given (some (.mk .selfValue q))) p) x := by
  have base := (self_term (Φ := Φ) (p := q) (d := d) r self bound).expect nb
  unfold Term
  rw [tr.eq_def]
  simp only [r.no,r.check ty,Bind.bind,Except.bind,same_layout r.tables lay,r.tables.types,
    fields,layout]
  change (do
    let b ← trAt (d+2) Φ Γ cx u (.mk .selfValue q)
    _) = _
  rw [base]
  simp only [Bind.bind,Except.bind,variableAt] at values ⊢
  erw [values]
  have tuple : tupOf [u] [⟨u,x⟩] = .ok x := by
    unfold tupOf
    simp only [List.map_cons,List.map_nil,↓reduceDIte]
    rfl
  dsimp only
  rw [tuple]
  simp [Tm.at?,Tm.cast,Front.tupTy]
  rfl

theorem initial_single {id t a fs name p z given} {f : Check.Field} {i l}
    (r : Recorded cx t a)
    (ty : a.ty (slot p) = some (.def_ id))
    (lay : Front.lay t Front.layDepth (.def_ id) = some u)
    (fields : t.types[id]? = some ⟨name,.struct fs⟩)
    (layout : fs.mapM (fun fd => cx.lay fd.ty) = .ok [u])
    (one : fs = [f])
    (left : given.find? (·.1.text == f.name) = some (i,some l))
    (first : trDest d Φ Γ cx f.ty u l = .ok x) :
    Term cx (d+2) (.mk (.struct z [] given none) p) x := by
  have values : trFields (d+1) Φ Γ cx fs [u] given none = .ok [⟨u,x⟩] :=
    write_single none one left first
  have tuple : tupOf [u] [⟨u,x⟩] = .ok x := by
    unfold tupOf
    simp only [List.map_cons,List.map_nil,↓reduceDIte]
    rfl
  unfold Term
  rw [tr.eq_def]
  simp only [r.no,r.check ty,Bind.bind,Except.bind,same_layout r.tables lay,r.tables.types,
    fields,layout,values,tuple]
  simp [Tm.at?,Tm.cast,Front.tupTy]
  rfl

end

run_cmd Induction.audit ``four_range
run_cmd Induction.audit ``single_range
run_cmd Induction.audit ``four_tag
run_cmd Induction.audit ``write_single
run_cmd Induction.audit ``initial_single
run_cmd Induction.audit ``update_single
end F0029.Family.Decl
