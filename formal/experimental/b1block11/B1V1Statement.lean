import B1V1Binding

/- Private F0029 source statement. Both arms concern the original graph,
   invocation and source rows. No producer or executed IR in this type. -/
namespace B1.V1.Scheduled
open Surface SourceSem

def contract := "vrai.b1-source/1"

def Ordinary (g : Graph) (c : Scope.Invocation) : Prop :=
  ∃ st, Check.checkModel g c.model false = .ok st

structure NamedReport where
  name : String
  occurrence : Nat
  slot : Nat
  traceStates : Nat
  deriving DecidableEq, Repr

def NamedReport.receipt (t : NamedReport) (l : Layout) (r : Site) (ss : List Val) : Scope.Receipt Val :=
  ⟨l.binding,.failure (.predicateFalse t.slot) (.invariant r.written) ss⟩

inductive Report where
  | invariant (diagnosis : NamedReport)
  | closure (entries : Nat)
  deriving DecidableEq, Repr

structure NamedClaim (g : Graph) (c : Scope.Invocation) (l : Layout)
    (t : NamedReport) (ss : List Val) : Prop where
  request : ∃ r, l.sites[t.occurrence]? = some r ∧ atSlot l t.occurrence r ∧
    t.slot = r.physical ∧ t.name = String.intercalate "::" r.written.key ∧
    Outcome.evidence g c.model l.binding (t.receipt l r ss).claim = true
  offset : t.slot = l.delta + t.occurrence
  named : namesSlot g c.model (.predicateFalse t.slot) (.request t.occurrence) = true
  count : ss.length = t.traceStates
  order : agreeAt g c.model ss = true
  replay : Replay g c.model ss (.predicateFalse t.slot)
  engineNames : EngineNames g c.model ss (.predicateFalse t.slot)
  violation : Violation g c.model ss.reverse (.predicateFalse t.slot)
  refutes : ¬ Safe g c.model

-- The count is the size of the supplied cover. Unreachable members are allowed.
structure CoverClaim (g : Graph) (c : Scope.Invocation) (l : Layout)
    (n : Nat) (ss : List Val) : Prop where
  count : ss.length = n
  nonempty : ss ≠ []
  accepted : Outcome.evidence g c.model l.binding (.closure ss) = true
  closed : ∃ ctx starts, load g c.model = .ready ctx starts ∧ Closure ctx starts ss ∧
    ∀ v, Reachable ctx starts v → v ∈ ss
  safe : Safe g c.model

structure Certifies (tag : String) (g : Graph) (c : Scope.Invocation)
    (l : Layout) (t : Report) (ss : List Val) : Prop where
  issuer : tag = contract
  checker : Ordinary g c
  bound : Bound g c l
  engine : l.binding.mode = .engineLinked
  crossed : cross g c l = true
  agreement : Agreement g c.model l
  agrees : Outcome.Agrees g c.model l.binding
  verdict : match t with
    | .invariant r => NamedClaim g c l r ss
    | .closure n => CoverClaim g c l n ss

-- For one chronological trace the engine's final diagnosis is functional.
-- The range prefix then fixes the written ordinal, even with repeated names.
private theorem NamedClaim.unique {g c l r r' ss}
    (a : NamedClaim g c l r ss) (b : NamedClaim g c l r' ss) : r = r' := by
  have left := a.engineNames
  have right := b.engineNames
  have slot : r.slot = r'.slot := by
    unfold EngineNames at left right
    split at left
    · next _ _ _ loaded last =>
        rw [loaded,last] at right
        exact Failure.predicateFalse.inj (Option.some.inj (Res.ok.inj (left.symm.trans right)))
    · contradiction
  have idx := Nat.add_left_cancel (a.offset.symm.trans (slot.trans b.offset))
  obtain ⟨x,xs,_,_,nx,_⟩ := a.request
  obtain ⟨y,ys,_,_,ny,_⟩ := b.request
  rw [idx] at xs
  cases Option.some.inj (xs.symm.trans ys)
  have len := a.count.symm.trans b.count
  have name := nx.trans ny.symm
  cases r
  cases r'
  exact NamedReport.mk.injEq .. |>.mpr ⟨name,idx,slot,len⟩

-- Layout depends only on the original graph and invocation. The two
-- certificates may use different witnesses and have different reports.
theorem Certifies.layout_unique {tag tag' g c l l' t t' ss ss'}
    (a : Certifies tag g c l t ss) (b : Certifies tag' g c l' t' ss') : l = l' :=
  (a.bound.unique b.bound).1

-- The rows, graph and invocation are fixed. Different valid covers may
-- have different sizes, and a violation can have more than one trace.
theorem Certifies.unique {tag tag' g c l l' t t' ss}
    (a : Certifies tag g c l t ss) (b : Certifies tag' g c l' t' ss) :
    tag = tag' ∧ l = l' ∧ t = t' := by
  cases a.layout_unique b
  refine ⟨a.issuer.trans b.issuer.symm,rfl,?_⟩
  have x := a.verdict
  have y := b.verdict
  cases t <;> cases t'
  · exact congrArg Report.invariant (NamedClaim.unique x y)
  · exact (x.refutes y.safe).elim
  · exact (y.refutes x.safe).elim
  · exact congrArg Report.closure (x.count.symm.trans y.count)

#print axioms Certifies.layout_unique
#print axioms Certifies.unique
end B1.V1.Scheduled
