import SpecializationGeneralRaw
import SpecializationGeneralExamples

/-! Canonical production range domains across specialization schedules (#584). -/
namespace Independence.General
open Surface Check Selector F0029.Raw.Provider.Controls

set_option maxHeartbeats 1800000
set_option maxRecDepth 8192
set_option pp.maxSteps 300

open Pipeline.Surface.Tr

variable {s t : St} {a : Call → Prop} {c : Catalog} {qs xs ys : List Call}
  {q : Call} {lo : Int} {sp : Span} {hi b : Endpoint}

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

/-- The first writer at either key can be an exclusive upper endpoint.
Use its checked predecessor even when it supplies the lower literal, or
when both reads come from the same entry. -/
theorem literalRange {Δ : TypedTLA.TyEnv} {x y : Endpoint} (hx : x.Fits) (hy : y.Fits) :
    recordedRange (Φ := .empty) (Γ := Δ) (Tm.intLit x.literal,x.exclusive)
      (Tm.intLit y.literal,y.exclusive) =
      Tm.rangeSet (Tm.intLit x.number) (Tm.intLit y.number) := by
  have upper (l : Tm .empty Δ .int) :
      (if y.exclusive then exclBounds l (Tm.intLit y.literal) else (l,Tm.intLit y.literal)) =
        (l,Tm.intLit y.number) := by
    cases ey : y.exclusive with
    | false => simp [Endpoint.number,ey]
    | true => simp only [Endpoint.number,ey,↓reduceIte,exclusiveBounds _ (hy ey)]
  simp only [recordedRange,upper]
  cases ex : x.exclusive with
  | false => simp [Endpoint.number,ex]
  | true => simp [Endpoint.number,ex,Tm.intLit,hx ex]

/-- A canonical production domain for any spelling of a resolved hit.
A bound term is translated in the ordinary context and with sufficient
fuel for tyDom, trBound, trAt and the literal. -/
theorem Accepted.domain (ok : Accepted c qs)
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
  obtain ⟨x,u,_,fx,_,nx,left⟩ := origin.read w vl l
  obtain ⟨y,v,_,fy,_,ny,right⟩ := origin.read w vr r
  have first := literalBound ordinary blank lits back left k unit fn Δ
  have last := literalBound ordinary blank lits back right k unit fn Δ
  have low : lo = x.number := nx
  refine ⟨z,run,?_⟩
  rw [tyDom]
  simp only [first,last,bindOk,literalRange fx fy,← low,← ny]
  rfl

def Catalog.domainCode (c : Catalog) (xs : List Call) (l h : String)
    (fuel unit : Nat) (fn : String) (Δ : TypedTLA.TyEnv) : E TypedTLA.Expr := do
  let s ← (c.batch.check xs).mapError (·.msg)
  return (← tyDom fuel .empty Δ (outside s unit fn) (.range l h)).tm.e

/-- Observe the domain in the same enclosing core model on both schedules.
The second schedule need only mention an alias of the resolved request. -/
theorem Accepted.domainObservations (ok : Accepted c qs) (sx : xs ⊆ qs) (sy : ys ⊆ qs)
    {p : Call} (l : q ∈ xs) (r : p ∈ ys) (same : (c.spec q).id = (c.spec p).id)
    (e : q.extra = some (.interval lo sp hi))
    (k unit : Nat) (fn : String) (Δ : TypedTLA.TyEnv) (ρ : TypedTLA.ValEnv)
    (plug : TypedTLA.Expr → Pipeline.Model) :
    observeCode ρ plug (c.domainCode xs (lower lo sp).key hi.key (k+4) unit fn Δ) =
      observeCode ρ plug (c.domainCode ys (lower lo sp).key hi.key (k+4) unit fn Δ) := by
  obtain ⟨s,left,ds⟩ := ok.domain sx l (sx l) rfl e k unit fn Δ
  obtain ⟨t,right,dt⟩ := ok.domain sy r (sx l) same e k unit fn Δ
  simp only [Catalog.domainCode,left,right,Except.mapError,bindOk,ds,dt]

namespace Fresh

/-- The three #584 schedules give the same observations at every
admissible domain fuel, for any common environment and enclosing model. -/
theorem lowerComparison (k : Nat) (ρ : TypedTLA.ValEnv)
    (plug : TypedTLA.Expr → Pipeline.Model) :
    let see := fun xs => observeCode ρ plug
      (catalog.domainCode xs "1" "3" (k+4) 1 "sample" (fun _ => none))
    see [opened,low] = see [low,opened] ∧
    see [opened,low] = see [closed,low] := by
  have compare (ys : List Call) (sub : ys ⊆ rangeVocabulary) (hit : low ∈ ys) :=
    roles.domainObservations (xs := [opened,low]) (q := low)
      (lo := 1) (sp := atPos 260) (hi := ⟨3,atPos 263,false⟩)
      (by simp [List.cons_subset,rangeVocabulary,vocabulary]) sub (by simp)
      hit rfl rfl k 1 "sample" (fun _ => none) ρ plug
  exact ⟨compare [low,opened] (by simp [List.cons_subset,rangeVocabulary,vocabulary]) (by simp),
    compare [closed,low] (by simp [List.cons_subset,rangeVocabulary,vocabulary]) (by simp)⟩

end Fresh

end Independence.General
