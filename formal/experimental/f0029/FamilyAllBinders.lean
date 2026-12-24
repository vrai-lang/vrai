import FamilyForallTr

namespace F0029.Family.Decl
open _root_.Surface Pipeline.Surface Pipeline.Surface.Tr TypedTLA

set_option maxRecDepth 32768
set_option maxHeartbeats 450000
set_option Elab.async false

variable {Φ : FnTyEnv} {Γ : TyEnv} {cx : Cx} {d : Nat}

theorem all_entry {t a es e w b} {v : Tm Φ Γ .bool} (r : Recorded cx t a)
    (body : trQuant d Φ Γ cx true es [] e = .ok v) :
    Term cx (d+1) (.mk (.quant .all es (.mk [] e w)) b) v := by
  unfold Term
  rw [tr.eq_def]
  simp only [r.no,body]
  rfl

theorem all_done {e} {v : Tm Φ Γ .bool}
    (body : Term cx d e v) :
    trQuant (d+3) Φ Γ cx true [] [] e = .ok v := by
  rw [trQuant.eq_def]
  exact bool_block body

theorem all_cons {t a i name labels n q p te z e es} {x : Ident}
    {v : Tm Φ (Γ.extend ((cx.quantVar x.text).name x.text) .atom) .bool}
    (r : Recorded cx t a)
    (atoms : t.types[i]? = some ⟨name,.atoms labels⟩) (size : labels.length = n)
    (bound : a.pat (slot p) = some (.def_ i))
    (body : trQuant (d+3) Φ (Γ.extend ((cx.quantVar x.text).name x.text) .atom)
      ((cx.quantVar x.text).bind x.text) true es [] e = .ok v) :
    trQuant (d+4) Φ Γ cx true (varBinder x q p te z :: es) [] e = .ok
      (Tm.forallIn ((cx.quantVar x.text).name x.text) (actorSet n) v) := by
  have binder : cx.patTyRec cx.unit p = some (.def_ i) := by
    rw [r.unit,(ordinary_reads r.plain r.book _).2.2.1,bound]
  rw [← r.tables.types] at atoms
  subst n
  rw [trQuant.eq_def]
  simp only [varBinder,_root_.Surface.Pattern.sp,actor_domain (te := te) d atoms r.plain.bases binder,
    setElem,Bind.bind,Except.bind,pure,Except.pure,as_type,bindPat,Cx.quantScope,wrapLets]
  rw [body]
  rfl


run_cmd Induction.audit ``all_entry
run_cmd Induction.audit ``all_done
run_cmd Induction.audit ``all_cons
end F0029.Family.Decl
