import SpecializationGeneralDrain

/-! SI-05 for qualified source catalogs. Inputs are syntactic well-formedness,
selector typing, name separation, membership and resource bounds. No
successful checker run, recording trace or output equality is an input. -/
namespace Independence.General
open Surface Check Selector F0029.Raw.Provider.Controls


set_option maxHeartbeats 1800000
set_option maxRecDepth 8192
set_option pp.maxSteps 300

variable {c : Catalog} {a : Call → Prop} {s t : St} {p q : Call} {r : Spec} {f : Decl}
  {xs ys : List Call}

theorem BoundRead.alias {x y : Endpoint} (h : BoundRead s x)
    (vx : x.Valid) (vy : y.Valid) (same : x.key = y.key) : BoundRead s y := by
  have n := vx.2
  rw [same,vy.2] at n
  unfold BoundRead at h ⊢
  rw [same,Option.some.inj n.symm] at h
  exact h

/-- Shared reads agree even when the other schedule only mentions a
different spelling or caller for this resolved tuple. -/
theorem Call.reads.alias (h : q.reads s) (vp : p.Valid c) (vq : q.Valid c)
    (same : c.spec p = c.spec q) : p.reads s := by
  intro lo sp hi e
  have tags := congrArg Spec.tag same
  simp only [Catalog.spec,e,Option.map] at tags
  obtain ⟨l,r⟩ := vp.2.2.2 _ e
  cases eq : q.extra with
  | none => simp [eq] at tags
  | some x =>
    have good := vq.2.2.2 _ eq
    cases x with
    | other b => cases b <;> simp [eq,Extra.type,Arg.type] at tags
    | interval m u b =>
      simp only [eq,Option.some.injEq,Extra.type,Ty.range.injEq] at tags
      obtain ⟨first,last⟩ := h m u b eq
      exact ⟨first.alias good.1 l tags.1.symm,last.alias good.2 r tags.2.symm⟩

theorem Recorded.stable (left : Recorded r f s) (right : Recorded r f t) (fuel : Nat) :
    translate s (r.key f) fuel = translate t (r.key f) fuel := by
  obtain ⟨tree,site,lp⟩ := left
  obtain ⟨other,eq,rp⟩ := right
  rw [site] at eq
  cases eq
  exact Profile.stable lp rp fuel

theorem Selectors.shared (w : Selectors c a)
    (vx : All a xs) (vy : All a ys) (fx : c.Fits xs) (fy : c.Fits ys)
    (l : p ∈ xs) (r : q ∈ ys) (same : (c.spec p).id = (c.spec q).id) :
    ∃ s t, c.batch.check xs = .ok s ∧ c.batch.check ys = .ok t ∧
      p.reads s ∧ p.reads t ∧ q.reads s ∧ q.reads t ∧
      ∀ f ∈ (c.spec p).owner.methods,
        Recorded (c.spec p) f s ∧ Recorded (c.spec p) f t := by
  obtain ⟨s,left,ps⟩ := w.check vx fx
  obtain ⟨t,right,pt⟩ := w.check vy fy
  have vp := w.valid _ (vx _ l)
  have vq := w.valid _ (vy _ r)
  have eq := w.well.resolved vp vq same
  obtain ⟨hs,ms⟩ := ps _ l
  obtain ⟨ht,mt⟩ := pt _ r
  rw [← eq] at mt
  exact ⟨s,t,left,right,hs,ht.alias vp vq eq,hs.alias vq vp eq.symm,ht,
    fun f hf => ⟨ms f hf,mt f hf⟩⟩

/-- Same resolved declaration and type arguments, arbitrary unrelated
prefixes, suffixes, orders and repetitions. This includes exact refusals
and the translator's own fuel errors at every common fuel. -/
theorem Selectors.independent (w : Selectors c a)
    (vx : All a xs) (vy : All a ys) (fx : c.Fits xs) (fy : c.Fits ys)
    (l : p ∈ xs) (r : q ∈ ys) (same : (c.spec p).id = (c.spec q).id)
    (hf : f ∈ (c.spec p).owner.methods) (fuel : Nat) :
    c.batch.code xs ((c.spec p).key f) fuel =
      c.batch.code ys ((c.spec q).key f) fuel := by
  obtain ⟨s,t,left,right,_,_,_,_,both⟩ := w.shared vx vy fx fy l r same
  have eq := w.well.resolved (w.valid _ (vx _ l)) (w.valid _ (vy _ r)) same
  rw [← eq,Batch.code,Batch.code,left,right]
  exact (both f hf).1.stable (both f hf).2 fuel

theorem Selectors.observations (w : Selectors c a)
    (vx : All a xs) (vy : All a ys) (fx : c.Fits xs) (fy : c.Fits ys)
    (l : p ∈ xs) (r : q ∈ ys) (same : (c.spec p).id = (c.spec q).id)
    (hf : f ∈ (c.spec p).owner.methods) (fuel : Nat) (ρ : TypedTLA.ValEnv)
    (plug : TypedTLA.Expr → Pipeline.Model) :
    observeCode ρ plug (c.batch.code xs ((c.spec p).key f) fuel) =
      observeCode ρ plug (c.batch.code ys ((c.spec q).key f) fuel) := by
  rw [w.independent vx vy fx fy l r same hf]

/-- Keep the production diagnostics in Batch.check. At the comparison
boundary reserve a separate result for insufficient pending rounds, with
the two required counts. A mismatch can only occur in the compared case. -/
inductive Comparison (α : Type) where
  | exhausted (left right : Nat)
  | compared (left right : α)

def Comparison.disagrees {α : Type} : Comparison α → Prop
  | .exhausted .. => False
  | .compared x y => x ≠ y

def Catalog.compare {α : Type} (c : Catalog) (xs ys : List Call)
    (left right : Unit → α) : Comparison α :=
  if c.rounds xs ≤ checkDepth ∧ c.rounds ys ≤ checkDepth then .compared (left ()) (right ())
  else .exhausted (c.rounds xs) (c.rounds ys)

theorem Selectors.comparison (w : Selectors c a)
    (vx : All a xs) (vy : All a ys) (l : p ∈ xs) (r : q ∈ ys)
    (same : (c.spec p).id = (c.spec q).id) (hf : f ∈ (c.spec p).owner.methods)
    (fuel : Nat) (ρ : TypedTLA.ValEnv) (plug : TypedTLA.Expr → Pipeline.Model) :
    let result := c.compare xs ys
      (fun _ => observeCode ρ plug (c.batch.code xs ((c.spec p).key f) fuel))
      (fun _ => observeCode ρ plug (c.batch.code ys ((c.spec q).key f) fuel))
    ¬result.disagrees ∧
      (result = .exhausted (c.rounds xs) (c.rounds ys) ↔
        c.batch.check xs = .error limit ∨ c.batch.check ys = .error limit) := by
  rw [w.exhausted vx,w.exhausted vy]
  simp only [Catalog.compare,Catalog.Fits]
  split
  next room =>
    rw [w.observations vx vy room.1 room.2 l r same hf fuel ρ plug]
    simp [Comparison.disagrees,room.1,room.2]
  next over =>
    simp only [Comparison.disagrees,not_false_eq_true,true_and,true_iff]
    exact Classical.not_and_iff_not_or_not.mp over

end Independence.General
