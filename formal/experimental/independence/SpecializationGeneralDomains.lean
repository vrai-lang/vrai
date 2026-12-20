import SpecializationGeneralRaw
import SpecializationGeneralExamples

/-! A separate source condition for production tyDom reads in the ordinary context. -/
namespace Independence.General
open Surface Check Selector F0029.Raw.Provider.Controls

set_option maxHeartbeats 1800000
set_option maxRecDepth 8192
set_option pp.maxSteps 300

open Pipeline.Surface.Tr

variable {s t : St} {a : Call → Prop} {c : Catalog} {qs xs : List Call}
  {q : Call} {lo : Int} {sp : Span} {hi b : Endpoint}

def apart (p q : Call) : Bool :=
  match p.extra, q.extra with
  | some (.interval _ _ h), some (.interval l u _) =>
      !h.exclusive || h.key != (lower l u).key
  | _,_ => true

/-- No exclusive upper key in the vocabulary can supply a lower read.
Shared upper keys, including differently spelled aliases, are permitted. -/
def separate (qs : List Call) := qs.all fun p => qs.all (apart p)

theorem separate.lower (safe : separate qs = true) (hq : q ∈ qs)
    (e : q.extra = some (.interval lo sp hi)) (src : Source (· ∈ qs) b)
    (eq : (General.lower lo sp).key = b.key) : b.exclusive = false := by
  obtain ⟨p,hp,l,u,h,ex,rfl|rfl⟩ := src
  · rfl
  · have yes := List.all_eq_true.mp (List.all_eq_true.mp safe p hp) q hq
    simp [apart,ex,e,eq] at yes
    exact yes

theorem Inputs.source (w : Inputs c a) (src : Source a b) : b.Valid := by
  obtain ⟨p,hp,l,u,h,e,side⟩ := src
  have valid := (w.valid p hp).2.2.2 _ e
  rcases side with rfl|rfl
  · exact valid.1
  · exact valid.2

theorem Origins.read (h : Origins a s) (w : Inputs c a) (hb : b.Valid)
    (read : BoundRead s b) :
    ∃ d u, Source a d ∧ d.Fits ∧ b.key = d.key ∧ b.number = d.number ∧
      s.boundExprs.get? b.key = some (d.expr,u,d.exclusive) := by
  obtain ⟨v,hv,_⟩ := Option.bind_eq_some_iff.mp read.2
  obtain ⟨d,src,eq,u,rfl⟩ := h _ _ hv
  have good := w.source src
  refine ⟨d,u,src,good.1,eq,?_,hv⟩
  have n := hb.2
  rw [eq,good.2] at n
  exact Option.some.inj n.symm

def outside (s : St) (u : Nat) (fn : String) : Cx := {st := s,unit := u,fn}

theorem literalBound (plain : Ordinary t) (blank : Blank t)
    (lits : s.tyAt = t.tyAt) (back : Same "" s t)
    {key : String} {u : Nat}
    (hit : s.boundExprs.get? key = some (b.expr,u,b.exclusive))
    (k unit : Nat) (fn : String) (Δ : TypedTLA.TyEnv) :
    trBound (k+3) .empty Δ (outside s unit fn) key = .ok (Tm.intLit b.literal,b.exclusive) := by
  rw [trBound]
  simp only [outside,hit,Endpoint.expr,trAt,tr,bvAt,Cx.tyAtRec,Cx.wantAtRec,
    back.types,back.wants,back.ordinary,lits,blank.types,blank.wants,blank.fallback]
  cases e : t.tyAt.get? (u,b.span.lo,b.span.hi) with
  | none => simp; rfl
  | some v =>
    obtain rfl := plain.literals _ _ e
    simp; rfl

theorem exclusiveBounds {Δ : TypedTLA.TyEnv} (l : Tm .empty Δ .int)
    {n : Int} (safe : boundPred? n = some (n-1)) :
    exclBounds l (Tm.intLit n) = (l,Tm.intLit (n-1)) := by
  have good : TypedTLA.inI64 n ∧ TypedTLA.inI64 (n-1) := by
    unfold boundPred? at safe
    split at safe
    next ok =>
      simp only [bvFits,Bool.and_eq_true,decide_eq_true_eq] at ok
      unfold TypedTLA.inI64
      omega
    · contradiction
  have ev : TypedTLA.evalM Pipeline.Surface.elabCfg .empty (fun _ => none) (.intLit n) =
      .ok (.int n) := by
    exact TypedTLA.IntMode.chk_of .checked64 good.1
  simp only [exclBounds,Tm.intLit,ev,TypedTLA.inI64b_iff.mpr good.1,
    TypedTLA.inI64b_iff.mpr good.2,Bool.not_true,Bool.false_eq_true,↓reduceIte]

/-- A canonical production domain for any spelling of a resolved hit.
A bound term is translated in the ordinary context and with sufficient
fuel for tyDom, trBound, trAt and the literal. -/
theorem Accepted.domain (ok : Accepted c qs) (safe : separate qs = true)
    (sub : xs ⊆ qs) {p : Call} (old : p ∈ xs) (hq : q ∈ qs)
    (same : (c.spec q).id = (c.spec p).id)
    (e : q.extra = some (.interval lo sp hi))
    (k unit : Nat) (fn : String) (Δ : TypedTLA.TyEnv) :
    ∃ z, c.batch.check xs = .ok z ∧
      tyDom (k+4) .empty Δ (outside z unit fn) (.range (lower lo sp).key hi.key) =
        .ok ⟨.set .int,Tm.rangeSet (Tm.intLit lo) (Tm.intLit hi.number)⟩ := by
  obtain ⟨z,run,records⟩ := ok.records sub
  obtain ⟨origin,t,ordinary,blank,lits,back⟩ :=
    ok.selectors.origins (fun _ h => sub h) (ok.room sub) run
  have w := ok.selectors.toInputs
  have vp := w.valid p (sub old)
  have vq := w.valid q hq
  have reads := (records p old).1.alias vq vp (w.well.resolved vq vp same)
  obtain ⟨l,r⟩ := reads lo sp hi e
  obtain ⟨vl,vr⟩ := vq.2.2.2 _ e
  obtain ⟨x,u,src,_,eq,nx,left⟩ := origin.read w vl l
  obtain ⟨y,v,_,fit,_,ny,right⟩ := origin.read w vr r
  have flag := separate.lower safe hq e src eq
  have loEq : x.literal = lo := by
    simpa only [Endpoint.number,lower,flag,Bool.false_eq_true,↓reduceIte] using nx.symm
  have first := literalBound ordinary blank lits back left k unit fn Δ
  have last := literalBound ordinary blank lits back right k unit fn Δ
  rw [flag,loEq] at first
  refine ⟨z,run,?_⟩
  rw [tyDom]
  simp only [first,last,bindOk,ny]
  cases ey : y.exclusive with
  | false => simp only [Endpoint.number,ey,Bool.false_eq_true,↓reduceIte]; rfl
  | true =>
    simp only [Endpoint.number,ey,↓reduceIte,exclusiveBounds _ (fit ey)]
    rfl

namespace Fresh

/-- Method acceptance does not rely on the extra domain condition.
The earlier collision remains a valid selector schedule. -/
theorem roles : separate vocabulary = true ∧ separate (low :: vocabulary) = false ∧
    Infer.withinBudget catalog (low :: vocabulary) = true := by
  decide +kernel

end Fresh

end Independence.General
