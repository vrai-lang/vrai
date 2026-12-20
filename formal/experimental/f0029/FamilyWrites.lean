import FamilyParts

namespace F0029.Family.Decl
open _root_.Surface Pipeline.Surface Pipeline.Surface.Tr TypedTLA

variable {cx : Cx} {t : Check.St} {a : Notes}
variable {Φ : FnTyEnv} {Γ : TyEnv} {d : Nat} {p : Span}

theorem singleton_term {x c τ} {v : Tm Φ Γ τ}
    (r : Recorded cx t a)
    (ty : a.ty (slot p) = some c)
    (lay : Front.lay t Front.layDepth c = some (.set τ))
    (ok : notBits τ = true) (arg : Term cx d x v) :
    Term cx (d+3) (.mk (.set [x]) p) (setLit τ [v]) := by
  have val := arg.expect ok
  unfold Term
  rw [tr.eq_def]
  simp only [r.no,Cx.tyAt,r.check ty,Bind.bind,Except.bind,same_layout r.tables lay]
  rw [trListAt.eq_def]
  simp only [val,trListAt.eq_def (d+1)]
  rfl

theorem write_term {b f q k x i j} {m : Ident} {τ : TypedTLA.Ty}
    {base : Tm Φ Γ (.map .atom τ)} {key : Tm Φ Γ .atom} {v : Tm Φ Γ τ}
    (r : Recorded cx t a) (op : m.text = "update")
    (ty : a.ty (slot q) = some (.map i j))
    (builtin : a.res (slot m.span) = none)
    (ok : notBits τ = true)
    (map : Term cx (d+1) (.mk (.field b f) q) base)
    (index : Term cx d k key) (value : Term cx d x v) :
    Term cx (d+3) (.mk (.method (.mk (.field b f) q) m [.mk none k,.mk none x]) p)
      (Tm.mapUpdate base key v) := by
  have arg := index.expect rfl
  have data := value.expect ok
  have miss : cx.resAtRec cx.unit m.span = none := by
    rw [r.unit,(ordinary_reads r.plain r.book m.span).2.1,builtin]
  unfold Term at *
  rw [tr.eq_def]
  simp only [r.no]
  rw [trMethod.eq_def]
  simp only [_root_.Surface.Expr.sp,r.check ty,Bind.bind,Except.bind,readsHandler,
    pure,Except.pure,map,miss,op,castMethod,List.getElem?_cons_zero,List.getElem?_cons_succ,
    arg,data,as_type]

theorem destination {e c τ} {v : Tm Φ Γ τ} (r : Recorded cx t a)
    (ordinary : natNested c = false) (notNat : (c == .nat) = false)
    (ok : notBits τ = true) (h : Term cx d e v) :
    trDest (d+2) Φ Γ cx c τ e = .ok v := by
  rw [trDest.eq_def]
  simp only [r.no,Option.isSome,ordinary,natDest,notNat,Bool.not_false,Bind.bind,Except.bind,
    Bool.false_eq_true,↓reduceIte,pure,Except.pure,h.expect ok]

run_cmd Induction.audit ``write_term
end F0029.Family.Decl
