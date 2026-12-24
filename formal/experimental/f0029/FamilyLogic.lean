import FamilyForallTr

namespace F0029.Family.Decl
open _root_.Surface Pipeline.Surface Pipeline.Surface.Tr TypedTLA

set_option maxRecDepth 32768
set_option maxHeartbeats 450000
set_option Elab.async false

variable {cx : Cx} {t : Check.St} {a : Notes}
variable {Φ : FnTyEnv} {Γ : TyEnv} {τ : TypedTLA.Ty} {d : Nat} {p : Span}

theorem different_term {l b} {v w : Tm Φ Γ τ}
    (r : Recorded cx t a) (op : Binary cx l b) (ok : notBits τ = true)
    (lhs : Term cx (d+1) l v) (rhs : Term cx d b w) :
    Term cx (d+3) (.mk (.binary .ne l b) p) (Tm.not (Tm.eq v w)) := by
  have arg := rhs.expect ok
  unfold Term at *
  rw [tr.eq_def]
  simp only [r.no]
  rw [trBinary.eq_def]
  simp only [op.lhs,op.rhs,lhs,Bind.bind,Except.bind,arg]
  rfl

theorem and_term {l b} {v w : Tm Φ Γ .bool}
    (r : Recorded cx t a) (op : Binary cx l b)
    (lhs : Term cx d l v) (rhs : Term cx d b w) :
    Term cx (d+3) (.mk (.binary .and l b) p) (Tm.and v w) := by
  have first := lhs.expect rfl
  have second := rhs.expect rfl
  unfold Term
  rw [tr.eq_def]
  simp only [r.no]
  rw [trBinary.eq_def]
  simp only [op.lhs,op.rhs,first,second]
  rfl

theorem not_term {e} {v : Tm Φ Γ .bool}
    (r : Recorded cx t a) (h : Term cx d e v) :
    Term cx (d+2) (.mk (.unary .not e) p) (Tm.not v) := by
  unfold Term
  rw [tr.eq_def]
  simp only [r.no,h.expect rfl]
  rfl

theorem two_set {x y c} {v w : Tm Φ Γ τ}
    (r : Recorded cx t a)
    (ty : a.ty (slot p) = some c)
    (lay : Front.lay t Front.layDepth c = some (.set τ))
    (ok : notBits τ = true)
    (first : Term cx (d+1) x v) (second : Term cx d y w) :
    Term cx (d+4) (.mk (.set [x,y]) p) (setLit τ [v,w]) := by
  unfold Term
  rw [tr.eq_def]
  simp only [r.no,Cx.tyAt,r.check ty,Bind.bind,Except.bind,same_layout r.tables lay]
  rw [trListAt.eq_def]
  simp only [first.expect ok,trListAt.eq_def (d+2),second.expect ok,trListAt.eq_def (d+1)]
  rfl

theorem literal_member {l es q} {v : Tm Φ Γ τ} {w : Tm Φ Γ (.set τ)}
    (r : Recorded cx t a) (op : Binary cx l (.mk (.set es) q))
    (ok : notBits τ = true) (lhs : Term cx d l v) (rhs : Term cx (d+1) (.mk (.set es) q) w) :
    Term cx (d+3) (.mk (.binary .in_ l (.mk (.set es) q)) p) (Tm.mem v w) := by
  have arg := lhs.expect ok
  unfold Term at *
  rw [tr.eq_def]
  simp only [r.no]
  rw [trBinary.eq_def]
  simp only [op.lhs,op.rhs,rhs,Bind.bind,Except.bind,arg,as_type]
  rfl


run_cmd Induction.audit ``different_term
run_cmd Induction.audit ``and_term
run_cmd Induction.audit ``not_term
run_cmd Induction.audit ``two_set
run_cmd Induction.audit ``literal_member
end F0029.Family.Decl
