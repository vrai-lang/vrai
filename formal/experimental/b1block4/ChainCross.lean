import ChainExamples

namespace B1.V1.Pass.Tests
open Surface F0029
set_option maxRecDepth 32768
set_option maxHeartbeats 16000000
set_option pp.maxSteps 80

-- Keep the selected key fixed. Independently substitute the caller's
-- body charge and compiled entry for the earlier leaf's.
def Crossed {g} (d : Data g) :=
  ∃ xs last a prior code b l t,
    Finished d.base xs (globals d.h.items) last ∧
    a.key = d.site.id.text ∧ b.fn = d.fn ∧
    Listed d.ctx xs last a prior code ∧ Listed d.ctx xs last b l (b.code t) ∧
    a.size ≠ b.size ∧
    (table xs).lookup a.key ≠ some b.size ∧
    ¬ Listed d.ctx xs last {a with size := b.size} prior code ∧
    last.functions.find? (·.key == a.key) ≠ some (b.code t) ∧
    ¬ Listed d.ctx xs last a prior (b.code t)

theorem crossed {g} {d : Data g} (ok : d.proven)
    (different : d.site.id.text ≠ d.fn.name.text) : Crossed d := by
  obtain ⟨_,_,pre,b,l,a,prior,qs,t,last,_,_,fn,_,p,_,_,done,caller,⟨code,leaf,_⟩,_⟩ := ok
  have sizes : a.size ≠ b.size := by
    have less := p.descent.smaller.2.1
    change max _ (a.size.expanded + 1) < b.size.expanded at less
    intro eq
    rw [eq] at less
    omega
  have wrong : (table (pre ++ [b])).lookup a.key ≠ some b.size :=
    fun hit => sizes (Option.some.inj (leaf.cost.symm.trans hit))
  have miss : last.functions.find? (·.key == a.key) ≠ some (b.code t) := by
    intro hit
    have same := congrArg Machine.Function.key (Option.some.inj (leaf.found.symm.trans hit))
    rw [leaf.name] at same
    apply different
    rw [p.use.name,← fn]
    exact same
  exact ⟨_,_,a,prior,code,b,l,t,done,p.use.name.symm,fn,leaf,caller,sizes,wrong,
    fun bad => wrong bad.cost,miss,fun bad => miss bad.found⟩

theorem distinctCharges : Crossed front ∧ Crossed back :=
  ⟨crossed implFirst (by decide +kernel),crossed implLast (by decide +kernel)⟩

-- Equal charges and signatures. Observe the different projected names
-- in the actual source and compiled bodies, even after restoring the
-- expected key on a substituted entry.
private def path : Expr → String
  | .mk (.path ⟨[x],_⟩) _ => x.text
  | _ => ""

private def projected (f : FnItem) : String :=
  match f.body with | .mk [] e _ => path e | _ => ""

private def compiled (code : Machine.Function) : String :=
  match code.body with | .piece (.inline e) => path e | _ => ""

private def lookup (l : Machine.Layout) (key : String) :=
  l.functions.find? (·.key == key)

private def other := strict.previous[1]'(by decide +kernel)

def EqualCharge :=
  ∃ xs last a prior code second,
    Finished strict.base xs (globals strict.h.items) last ∧
    Listed strict.ctx xs last a prior code ∧ a.key = "first" ∧
    (table xs).lookup "other" = some a.size ∧
    SourceSem.function? strict.ctx "other" = some other ∧
    lookup last "other" = some second ∧ code.params = second.params ∧
    code.result = second.result ∧
    ¬ Listed strict.ctx xs last {a with fn := {a.fn with body := other.body}} prior code ∧
    ¬ Listed strict.ctx xs last a prior {code with body := second.body}

-- This independent check inspects the result of the production helper
-- loop only in the negative control. It supplies no compilation premise.
private theorem bodies {l : Machine.Layout}
    (hit : first strict.base (globals strict.h.items) = .ok (l,[])) :
    ∃ left right, lookup l "first" = some left ∧ lookup l "other" = some right ∧
      left.params = right.params ∧ left.result = right.result ∧
      compiled left = "x" ∧ compiled right = "y" := by
  let out := (first strict.base (globals strict.h.items)).toOption.get (by decide +kernel)
  have same : first strict.base (globals strict.h.items) = .ok out := by rfl'
  cases (Prod.mk.inj (Except.ok.inj (same.symm.trans hit))).1
  exact ⟨(lookup out.1 "first").get (by decide +kernel),
    (lookup out.1 "other").get (by decide +kernel),by rfl',by rfl',by rfl',by rfl',by rfl',by rfl'⟩

theorem equalCharges : EqualCharge := by
  obtain ⟨_,_,pre,b,l,a,prior,qs,t,last,s,_,_,_,p,_,_,done,_,⟨code,leaf,_⟩,_⟩ := faultChain
  have key : a.key = "first" := p.use.name.symm.trans (by rfl')
  have hit := leaf.found
  rw [key] at hit
  obtain ⟨left,right,one,two,params,ret,x,y⟩ := bodies done.firstPass
  cases Option.some.inj (hit.symm.trans one)
  have equal : (table (pre ++ [b])).lookup "other" = some a.size := by
    have price := leaf.cost
    rw [key] at price
    have tab : chargeHelpers (globals strict.h.items) [] =
        some [("cap",⟨7,0,7,16⟩),("other",⟨2,0,2,2⟩),("first",⟨2,0,2,2⟩)] := by rfl'
    rw [← price,Option.some.inj (s.charges.symm.trans tab)]
    rfl
  refine ⟨_,_,_,_,code,right,done,leaf,key,equal,by rfl',two,params,ret,?_,?_⟩
  · intro bad
    have original : (SourceSem.function? strict.ctx a.key).map projected = some "x" := by
      rw [key]; rfl'
    have swapped : SourceSem.function? strict.ctx a.key =
        some {a.fn with body := other.body} := bad.original
    rw [swapped] at original
    change some "y" = some "x" at original
    contradiction
  · intro bad
    have eq := congrArg compiled (Option.some.inj (leaf.found.symm.trans bad.found))
    change compiled code = compiled right at eq
    rw [x,y] at eq
    contradiction

end B1.V1.Pass.Tests
