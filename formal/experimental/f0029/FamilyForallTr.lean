import FamilyInitialMap

namespace F0029.Family.Decl
open _root_.Surface Pipeline.Surface Pipeline.Surface.Tr TypedTLA

set_option maxRecDepth 32768
set_option maxHeartbeats 2000000
set_option Elab.async false

variable {Φ : FnTyEnv} {Γ : TyEnv} {cx : Cx} {d : Nat}

theorem bool_block {e} {v : Tm Φ Γ .bool} (term : Term cx d e v) :
    trBlockAt (d+2) Φ Γ cx .bool [] e = .ok v := by
  unfold Term at term
  rw [trBlockAt.eq_def]
  dsimp only
  rw [trBlock.eq_def]
  simp only [term,Bind.bind,Except.bind,as_type]

theorem all_term {t a i name labels n q p te z e w b} {x : Ident}
    {v : Tm Φ (Γ.extend ((cx.quantVar x.text).name x.text) .atom) .bool}
    (r : Recorded cx t a)
    (atoms : t.types[i]? = some ⟨name,.atoms labels⟩) (size : labels.length = n)
    (bound : a.pat (slot p) = some (.def_ i))
    (body : Term ((cx.quantVar x.text).bind x.text) d e v) :
    Term cx (d+5) (.mk (.quant .all [varBinder x q p te z] (.mk [] e w)) b)
      (Tm.forallIn ((cx.quantVar x.text).name x.text) (actorSet n) v) := by
  have binder : cx.patTyRec cx.unit p = some (.def_ i) := by
    rw [r.unit,(ordinary_reads r.plain r.book _).2.2.1,bound]
  rw [← r.tables.types] at atoms
  subst n
  have inside := bool_block body
  unfold Term
  rw [tr.eq_def]
  simp only [r.no]
  rw [trQuant.eq_def]
  simp only [varBinder,_root_.Surface.Pattern.sp,actor_domain (te := te) d atoms r.plain.bases binder,
    setElem,Bind.bind,Except.bind,pure,Except.pure,as_type,bindPat,Cx.quantScope,wrapLets]
  rw [trQuant.eq_def]
  simp only [inside]
  rfl

run_cmd Induction.audit ``all_term
end F0029.Family.Decl
