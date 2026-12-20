import FamilyTerms

namespace F0029.Family.Decl
open _root_.Surface Pipeline.Surface Pipeline.Surface.Tr TypedTLA

variable {cx : Cx} {t : Check.St} {a : Notes}
variable {Φ : FnTyEnv} {Γ : TyEnv} {τ : TypedTLA.Ty} {d : Nat} {p : Span}

theorem index_term {l b} {v : Tm Φ Γ (.map .atom τ)} {w : Tm Φ Γ .atom}
    (r : Recorded cx t a) (lhs : Term cx (d+1) l v) (rhs : Term cx d b w) :
    Term cx (d+2) (.mk (.index l b) p) (Tm.mapIdx v w) := by
  have key := rhs.expect rfl
  unfold Term at *
  rw [tr.eq_def]
  simp only [r.no,lhs,Bind.bind,Except.bind,as_type,key]
  rfl

structure Binary (cx : Cx) (l b : SExpr) : Prop where
  lhs : bvAt cx l.sp = none
  rhs : bvAt cx b.sp = none

theorem equal_term {l b} {v w : Tm Φ Γ τ}
    (r : Recorded cx t a) (op : Binary cx l b) (ok : notBits τ = true)
    (lhs : Term cx (d+1) l v) (rhs : Term cx d b w) :
    Term cx (d+3) (.mk (.binary .eq l b) p) (Tm.eq v w) := by
  have arg := rhs.expect ok
  unfold Term at *
  rw [tr.eq_def]
  simp only [r.no]
  rw [trBinary.eq_def]
  simp only [op.lhs,op.rhs,lhs,Bind.bind,Except.bind,arg]
  rfl

theorem or_term {l b} {v w : Tm Φ Γ .bool}
    (r : Recorded cx t a) (op : Binary cx l b)
    (lhs : Term cx d l v) (rhs : Term cx d b w) :
    Term cx (d+3) (.mk (.binary .or l b) p) (Tm.or v w) := by
  have first := lhs.expect rfl
  have second := rhs.expect rfl
  unfold Term
  rw [tr.eq_def]
  simp only [r.no]
  rw [trBinary.eq_def]
  simp only [op.lhs,op.rhs,first,second]
  rfl

theorem member_term {l b x q} {v : Tm Φ Γ τ} {w : Tm Φ Γ (.set τ)}
    (r : Recorded cx t a) (op : Binary cx l (.mk (.field b x) q))
    (ok : notBits τ = true) (lhs : Term cx d l v) (rhs : Term cx (d+1) (.mk (.field b x) q) w) :
    Term cx (d+3) (.mk (.binary .in_ l (.mk (.field b x) q)) p) (Tm.mem v w) := by
  have arg := lhs.expect ok
  unfold Term at *
  rw [tr.eq_def]
  simp only [r.no]
  rw [trBinary.eq_def]
  simp only [op.lhs,op.rhs,rhs,Bind.bind,Except.bind,arg,as_type]
  rfl

theorem union_term {l b} {v w : Tm Φ Γ (.set τ)}
    (r : Recorded cx t a) (op : Binary cx l b)
    (ok : notBits (.set τ) = true) (lhs : Term cx (d+1) l v) (rhs : Term cx d b w) :
    Term cx (d+3) (.mk (.binary .union l b) p) (Tm.setUnion v w) := by
  have arg := rhs.expect ok
  unfold Term at *
  rw [tr.eq_def]
  simp only [r.no]
  rw [trBinary.eq_def]
  simp only [op.lhs,op.rhs,lhs,Bind.bind,Except.bind,arg,setElem,pure,Except.pure,as_type]
  rfl

run_cmd Induction.audit ``or_term
run_cmd Induction.audit ``union_term
end F0029.Family.Decl
