import FamilyWrites

namespace F0029.Family.Decl
open _root_.Surface Pipeline.Surface Pipeline.Surface.Tr TypedTLA

variable {Φ : FnTyEnv} {Γ : TyEnv} {cx : Cx} {d : Nat}
variable {u v : TypedTLA.Ty} {x : Tm Φ Γ u} {y : Tm Φ Γ v}

theorem write_pair {fs : List Check.Field} {f g : Check.Field} {given : List (Ident × Option SExpr)}
    {i j l b} {base : Tm Φ Γ (.pair u v)}
    (two : fs = [f,g])
    (left : given.find? (·.1.text == f.name) = some (i,some l))
    (right : given.find? (·.1.text == g.name) = some (j,some b))
    (first : trDest d Φ Γ cx f.ty u l = .ok x)
    (second : trDest d Φ Γ cx g.ty v b = .ok y) :
    trFields (d+1) Φ Γ cx fs [u,v] given (some base) = .ok [⟨u,x⟩,⟨v,y⟩] := by
  rw [trFields.eq_def,two]
  simp only [List.zip_cons_cons,List.zip_nil_right,List.zipIdx_cons,List.zipIdx_nil,
    List.mapM_cons,List.mapM_nil,left,right,first,second]
  rfl

theorem struct_term {id t a fs name p q z given} {i : Ident} {var : TypedTLA.Var}
    (r : Recorded cx t a)
    (ty : a.ty (slot p) = some (.def_ id))
    (lay : Front.lay t Front.layDepth (.def_ id) = some (.pair u v))
    (fields : t.types[id]? = some ⟨name,.struct fs⟩)
    (layout : fs.mapM (fun fd => cx.lay fd.ty) = .ok [u,v])
    (bound : Γ var = some (.pair u v))
    (self : cx.self = some var)
    (values : trFields (d+2) Φ Γ cx fs [u,v] given (some (variableAt bound)) =
      .ok [⟨u,x⟩,⟨v,y⟩]) :
    Term cx (d+3) (.mk (.struct ⟨[i],z⟩ [] given (some (.mk .selfValue q))) p) (Tm.pair x y) := by
  have base := (self_term (Φ := Φ) (p := q) (d := d) r self bound).expect rfl
  unfold Term
  rw [tr.eq_def]
  simp only [r.no,r.check ty,Bind.bind,Except.bind,same_layout r.tables lay,r.tables.types,
    fields,layout]
  change (do
    let b ← trAt (d+2) Φ Γ cx (.pair u v) (.mk .selfValue q)
    _) = _
  rw [base]
  simp only [Bind.bind,Except.bind,variableAt] at values ⊢
  erw [values]
  have pair : tupOf [u,v] [⟨u,x⟩,⟨v,y⟩] = .ok (Tm.pair x y) := by
    unfold tupOf
    simp only [List.map_cons,List.map_nil,↓reduceDIte]
    rfl
  dsimp only
  rw [pair]
  simp [Tm.at?,Tm.cast,Front.tupTy]
  rfl

run_cmd Induction.audit ``struct_term
end F0029.Family.Decl
