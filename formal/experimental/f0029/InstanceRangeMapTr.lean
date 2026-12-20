import InstanceRangeDomain
import FamilyInitialPair
import FamilyIntTr

namespace F0029.Instance.Ranges
open _root_.Surface Family.Decl Pipeline.Surface Pipeline.Surface.Tr TypedTLA
set_option maxRecDepth 16384
set_option maxHeartbeats 1500000
set_option Elab.async false

variable {cx : Cx} {t : Check.St} {a : Notes}
variable {Φ : FnTyEnv} {Γ : TyEnv} {d : Nat}
variable {l u : String} {lo hi : Int} {excl : Bool}

theorem fromPattern {te p} (r : Recorded cx t a)
    (bound : a.pat (slot p) = some (.range l u))
    (range : Domain cx.st l u lo hi excl) :
    binderDom (d+6) Φ Γ cx p (.type te) =
      .ok (⟨.set .int,interval lo hi excl⟩,.range l u,true) := by
  have b : cx.patTyRec cx.unit p = some (.range l u) := by
    rw [r.unit,(ordinary_reads r.plain r.book _).2.2.1,bound]
  rw [binderDom,b]
  dsimp only
  rw [typeDom.eq_def]
  dsimp only
  rw [domain (cx := cx) range]
  rfl

theorem mapTerm {x b : Ident} {c p sp q bp pat te z e} {τ : TypedTLA.Ty}
    {v : Tm Φ (Γ.extend (cx.name b.text) .int) τ}
    (r : Recorded cx t a) (ty : a.ty (slot p) = some c)
    (lay : Front.lay t Front.layDepth c = some (.map .int τ))
    (bound : a.pat (slot pat) = some (.range l u))
    (range : Domain cx.st l u lo hi excl) (key : x.text = b.text)
    (body : trAt (d+6) Φ (Γ.extend (cx.name b.text) .int) (cx.bind b.text) τ e = .ok v) :
    Family.Decl.Term cx (d+7) (.mk (.mapOf (localExpr x q sp) e [varBinder b bp pat te z]) p)
      (Tm.mapOf (cx.name b.text) (interval lo hi excl) v) := by
  unfold Family.Decl.Term
  rw [tr.eq_def]
  simp only [r.no,Cx.tyAt,r.check ty,Bind.bind,Except.bind,same_layout r.tables lay,
    localExpr,varBinder,key,bne_self_eq_false,Bool.false_eq_true,↓reduceIte]
  rw [fromPattern (d := d) (te := te) r bound range]
  simp only [as_type,body]
  rfl

theorem intTerm {n p} (r : Recorded cx t a) (ty : a.ty (slot p) = some .int) :
    Family.Decl.Term cx (d+1) (.mk (.int n) p) (Tm.intLit (Φ := Φ) (Γ := Γ) n) := by
  apply int_term r
  rw [bvAt,r.unit,(ordinary_reads r.plain r.book _).1,ty]
  rfl

#print axioms mapTerm
#print axioms intTerm
run_cmd Induction.audit ``mapTerm
run_cmd Induction.audit ``intTerm
end F0029.Instance.Ranges
