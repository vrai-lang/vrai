import FamilyReturnTr

namespace F0029.Family.Decl
open _root_.Surface Pipeline.Surface Pipeline.Surface.Tr TypedTLA

set_option maxRecDepth 32768
set_option maxHeartbeats 2000000
set_option Elab.async false

variable {cx : Cx} {t : Check.St} {a : Notes}
variable {Φ : FnTyEnv} {Γ : TyEnv} {d : Nat} {p : Span}

theorem empty_term {c}
    (r : Recorded cx t a) (ty : a.ty (slot p) = some c)
    (lay : Front.lay t Front.layDepth c = some (.set .atom)) :
    Term cx (d+2) (.mk (.set []) p) (setLit (Φ := Φ) (Γ := Γ) .atom []) := by
  unfold Term
  rw [tr.eq_def]
  simp only [r.no,Cx.tyAt,r.check ty,Bind.bind,Except.bind,same_layout r.tables lay]
  rw [trListAt.eq_def]
  rfl

theorem map_term {x b : Ident} {i name labels c sp q bp pat te z e n} {τ : TypedTLA.Ty}
    {v : Tm Φ (Γ.extend (cx.name b.text) .atom) τ}
    (r : Recorded cx t a) (ty : a.ty (slot p) = some c)
    (lay : Front.lay t Front.layDepth c = some (.map .atom τ))
    (atoms : t.types[i]? = some ⟨name,.atoms labels⟩) (size : labels.length = n)
    (bound : a.pat (slot pat) = some (.def_ i)) (key : x.text = b.text)
    (body : trAt (d+3) Φ (Γ.extend (cx.name b.text) .atom) (cx.bind b.text) τ e = .ok v) :
    Term cx (d+4) (.mk (.mapOf (localExpr x q sp) e [varBinder b bp pat te z]) p)
      (Tm.mapOf (cx.name b.text) (actorSet n) v) := by
  have binder : cx.patTyRec cx.unit pat = some (.def_ i) := by
    rw [r.unit,(ordinary_reads r.plain r.book _).2.2.1,bound]
  rw [← r.tables.types] at atoms
  subst n
  unfold Term
  rw [tr.eq_def]
  simp only [r.no,Cx.tyAt,r.check ty,Bind.bind,Except.bind,same_layout r.tables lay,
    localExpr,varBinder,key,bne_self_eq_false,Bool.false_eq_true,↓reduceIte]
  rw [actor_domain (te := te) d atoms r.plain.bases binder]
  simp only [as_type,body]
  rfl

run_cmd Induction.audit ``map_term
end F0029.Family.Decl
