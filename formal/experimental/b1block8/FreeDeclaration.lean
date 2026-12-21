import FreeBody

namespace B1.V1.Receiver.Free
open Surface F0029 Strict

variable {ctx : SourceSem.Ctx} {prior base : Machine.Layout}
  {a : Pass.Entry} {pre : List Pass.Entry}

private theorem bindArgs {us vs} (r : Pass.Recorded a) (clean : Pass.Clean prior)
    (args : Parameters a.fn.params us vs) (ctx) (ρ : TypedTLA.ValEnv) :
    ∃ s, SourceSem.bindParams ctx ⟨[],none,[]⟩ a.fn.params us = .ok s ∧ s.self = none ∧
      Typed a.params s (enter ρ vs) (prior.scope a.fn.params (formalHints a.params)) := by
  have nd := (checked_helper r.lexical args).1
  have eq : a.params = vars vs := Option.some.inj (r.params.symm.trans args.formals)
  rw [eq]
  exact args.typed nd ctx ρ clean.tags clean.constants

-- The prefix is the one before this declaration. Parameter scope changes
-- the hints and scalar parameters but leaves the earlier functions alone.
private theorem declaration (r : Pass.Recorded a) (clean : Pass.Clean prior)
    (lib : Prefix ctx prior a.locals a.table pre) (height : a.size.height ≤ 256) :
    ∃ code, Compiled ctx prior a code := by
  have localLib : Prefix ctx (prior.scope a.fn.params (formalHints a.params))
      a.locals a.table pre := by
    obtain ⟨g,c,h,q,vs,xs,rest,base,top,src,bound,load,eq,built,fns,sigs,cost,all⟩ := lib
    exact ⟨g,c,h,q,vs,xs,rest,base,top,src,bound,load,eq,built,fns,sigs,cost,all⟩
  obtain ⟨_,_,args⟩ := Pass.parameterWitness r.params
  obtain ⟨_,_,absent,typed⟩ := bindArgs r clean args ctx (fun _ => none)
  obtain ⟨hint,col⟩ := Pass.scalarColumn r.ret clean.ranges
  have scan := r.size
  rw [bodySize,r.fn] at scan
  obtain ⟨code,ok⟩ := body localLib rfl r.body scan height hint typed absent
  refine ⟨code,hint,?_,ok.evidence,?_⟩
  · have check := r.lexical
    unfold Lex.helper at check
    simp only [bind,Option.bind_eq_some_iff,guard_ok] at check
    obtain ⟨_,guards,_⟩ := check
    simp only [Bool.and_eq_true] at guards
    obtain ⟨⟨⟨⟨⟨fn,spec⟩,types⟩,self⟩,allowed⟩,_⟩ := guards
    have empty : Typed [] ⟨[],none,[]⟩ (fun _ => none) prior := Typed.empty clean.tags clean.constants
    have name := (empty.variable allowed).1
    have ps := args.signature (checked_helper r.lexical args).1 clean.tags clean.constants clean.ranges
    have eq : a.params = vars _ := Option.some.inj (r.params.symm.trans args.formals)
    rw [← eq] at ps
    exact Leaf.scopedSignature (f := a.fn) (by simp only [fn,types,spec,name,self,Bool.and_self])
      ps (col.trans hint) ok.read
  · intro us vs args ρ
    obtain ⟨s,hit,self,aligned⟩ := bindArgs r clean args ctx ρ
    exact ⟨s,hit,self,ok.run aligned self⟩

-- Only earlier declarations supply semantic evidence. Neither the
-- current declaration nor any entry of the suffix can be used here.
theorem compileAt {g c h q starts xs rest} (src : Pass.Source g c h q xs)
    (bound : Within q.cost) (load : SourceSem.load g c.model = .ready ctx starts)
    (split : xs = pre ++ a :: rest) (built : Pass.Built base pre prior)
    (all : All ctx base pre) :
    ∃ code, Compiled ctx prior a code := by
  obtain ⟨r,before⟩ := src.ordered pre a rest split
  rw [List.nil_append] at before
  exact declaration r built.clean
    ⟨g,c,h,q,starts,xs,a :: rest,base,prior,src,bound,load,split,built,rfl,
      before.scope,before.prices,all⟩ (src.room bound (by rw [split]; simp)).1

end B1.V1.Receiver.Free
