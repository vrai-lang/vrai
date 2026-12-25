import FamilyGuard

namespace F0029.Family.Decl
open _root_.Surface Pipeline.Surface Pipeline.Surface.Tr TypedTLA

/-- The translator sees exactly these ordinary annotations and declarations. -/
structure Recorded (cx : Cx) (t : Check.St) (a : Notes) : Prop where
  unit : cx.unit = 0
  plain : Ordinary cx.st
  book : entriesAt cx.st = a
  tables : TranslationState cx.st t

variable {cx : Cx} {t : Check.St} {a : Notes}

theorem Recorded.no (r : Recorded cx t a) (p : Span) : cx.wantAtRec cx.unit p = none := by
  rw [r.unit]
  exact (ordinary_reads r.plain r.book p).2.2.2

theorem Recorded.use (r : Recorded cx t a) {p : Span} {v}
    (eq : a.res (slot p) = some v) : cx.resAtRec cx.unit p = some v := by
  rw [r.unit]
  exact (ordinary_reads r.plain r.book p).2.1.trans eq

theorem Recorded.check (r : Recorded cx t a) {p : Span} {c}
    (eq : a.ty (slot p) = some c) : cx.checkTy p = .ok c := by
  rw [Cx.checkTy,r.unit,(ordinary_reads r.plain r.book p).1,eq]
  rfl

def notBits : TypedTLA.Ty → Bool
  | .bv .. | .set (.bv ..) => false
  | _ => true

variable {Φ : FnTyEnv} {Γ : TyEnv} {τ : TypedTLA.Ty}

def Term (cx : Cx) (d : Nat) (e : SExpr) (v : Tm Φ Γ τ) : Prop :=
  tr d Φ Γ cx e = .ok ⟨τ,v⟩

theorem as_type {v : Tm Φ Γ τ} (what : String) :
    STm.at ⟨τ,v⟩ τ what = .ok v := by
  simp [STm.at,Tm.at?,Tm.cast]
  rfl

theorem Term.expect {d e} {v : Tm Φ Γ τ} (ok : notBits τ = true)
    (h : Term cx d e v) : trAt (d+1) Φ Γ cx τ e = .ok v := by
  unfold Term at h
  rw [trAt.eq_def]
  cases τ <;> try contradiction
  case set t =>
    cases t <;> first | contradiction | (simp only [h,Bind.bind,Except.bind]; exact as_type _)
  all_goals simp only [h,Bind.bind,Except.bind]; exact as_type _

theorem field_term {p q d id ds name ts i} {x : Ident}
    (r : Recorded cx t a)
    (ty : a.ty (slot p) = some (.def_ id))
    (fields : t.types[id]? = some ⟨name,.struct ds⟩)
    (clear : t.opaqueTys.contains id = false)
    (layout : ds.mapM (fun fd => cx.lay fd.ty) = .ok ts)
    (idx : ds.findIdx? (·.name == x.text) = some i)
    {v : Tm Φ Γ (Front.tupTy ts)} {u : Tm Φ Γ τ}
    (base : trAt d Φ Γ cx (Front.tupTy ts) (.mk .selfValue p) = .ok v)
    (project : Tm.field ts i v = .ok ⟨τ,u⟩) :
    Term cx (d+1) (.mk (.field (.mk .selfValue p) x) q) u := by
  unfold Term
  rw [tr.eq_def]
  simp only [r.no,_root_.Surface.Expr.sp,r.check ty,Bind.bind,Except.bind,readsHandler,
    r.tables.opaqueEq,clear,Bool.false_eq_true,↓reduceIte,pure,Except.pure,Cx.structFields,
    r.tables.types,fields,layout,idx,base,project]

run_cmd Induction.audit ``field_term
end F0029.Family.Decl
