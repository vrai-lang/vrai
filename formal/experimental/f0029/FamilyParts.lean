import FamilyOperators

namespace F0029.Family.Decl
open _root_.Surface Pipeline.Surface Pipeline.Surface.Tr TypedTLA

variable {cx : Cx} {t : Check.St} {a : Notes}
variable {Φ : FnTyEnv} {Γ : TyEnv} {d : Nat} {p : Span}

theorem no_bits (r : Recorded cx t a) (q : Span)
    (ok : (match a.ty (slot q) >>= Front.lay t Front.layDepth with
      | some (.bv ..) => false | _ => true) = true) : bvAt cx q = none := by
  rw [bvAt,r.unit,(ordinary_reads r.plain r.book q).1]
  rw [funext (layout_eq r.tables.types r.tables.opaqueEq Front.layDepth).1]
  split <;> first | rfl | (rename_i e; rw [e] at ok; contradiction)

theorem local_term {x : Ident} {v q}
    (r : Recorded cx t a) (eq : a.res (slot q) = some (.local_ x.text))
    (loc : cx.locals.lookup x.text = some v) (var : Γ v = some .atom) :
    Term cx (d+2) (localExpr x q p) (variableAt (Φ := Φ) var) :=
  local_ok Φ d (r.no _) (r.use eq) loc var

theorem self_term {v τ}
    (r : Recorded cx t a) (self : cx.self = some v) (var : Γ v = some τ) :
    Term cx (d+1) (.mk .selfValue p) (variableAt (Φ := Φ) var) :=
  self_ok Φ d (r.no _) self var

theorem tag_term {x : Ident} {i id name cs q} {v : Tm Φ Γ (.sum .bool .bool)}
    (r : Recorded cx t a) (eq : a.res (slot q) = some (.ctor (.def_ id) i))
    (tags : t.types[id]? = some ⟨name,.variant cs⟩)
    (empty : cs.map (fun k => k.fields.map (·.ty)) = [[],[]])
    (inj : nullary [.bool,.bool] i = .ok v) :
    Term cx (d+2) (localExpr x q p) v := by
  unfold Term localExpr
  rw [tr.eq_def]
  simp only [r.no]
  rw [trPath.eq_def]
  have payload : cx.payloadTys (.def_ id) = .ok [.bool,.bool] := by
    simp only [Cx.payloadTys,Cx.ctors,r.tables.types,tags,empty]
    rfl
  simp only [Cx.res,r.use eq,Bind.bind,Except.bind,pure,Except.pure,payload,inj]
  rfl

theorem two_fields {fs : List Check.Field} {j k : String} {u v x y}
    (r : Recorded cx t a) (shape : fs = [⟨j,u⟩,⟨k,v⟩])
    (first : Front.lay t Front.layDepth u = some x)
    (second : Front.lay t Front.layDepth v = some y) :
    fs.mapM (fun fd => cx.lay fd.ty) = .ok [x,y] := by
  subst fs
  simp only [List.mapM_cons,List.mapM_nil,same_layout r.tables first,same_layout r.tables second]
  rfl

run_cmd Induction.audit ``tag_term
end F0029.Family.Decl
