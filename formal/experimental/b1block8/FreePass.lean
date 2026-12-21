import FreeDeclaration

namespace B1.V1.Receiver.Free
open Surface F0029

variable {g : Graph} {c : _root_.Scope.Invocation} {h : Header} {q : Candidate}
  {ctx : SourceSem.Ctx} {starts} {xs : List Pass.Entry} {base last : Machine.Layout}

-- Reconstruct semantics for any producer prefix from the original source.
-- Recursion here is only on the declarations preceding the body. Actual
-- expressions inside it still descend on syntax in the entire caller scope.
theorem entries (src : Pass.Source g c h q xs) (bound : Within q.cost)
    (load : SourceSem.load g c.model = .ready ctx starts) (base : Machine.Layout) :
    All ctx base xs := by
  intro pre a rest prior eq built
  induction len : pre.length using Nat.strongRecOn generalizing pre a rest prior with
  | ind n ih =>
    apply compileAt src bound load eq built
    intro left earlier right l cut prefixBuilt
    have short : left.length < n := by rw [← len,cut]; simp
    exact ih left.length short left earlier (right ++ a :: rest) l
      (by rw [eq,cut,List.append_assoc]; rfl) prefixBuilt rfl

-- The preceding proof supplies the step for the real first pass, with
-- no pending declarations. The producer then restores source order.
theorem finish (formed : Formed g c h q) (bound : Within q.cost)
    (load : SourceSem.load g c.model = .ready ctx starts)
    (clean : Pass.Clean base) (empty : base.functions = []) :
    ∃ xs last, Pass.Source g c h q xs ∧ Pass.Finished base xs (globals h.items) last ∧
      All ctx base xs := by
  obtain ⟨xs,src⟩ := Pass.source formed
  have all := entries src bound load base
  obtain ⟨last,done⟩ := Pass.finish src clean empty all.compile
  exact ⟨xs,last,src,done,all⟩

-- Project one actual entry from the reordered table. Bind all four views
-- to this declaration and its exact body, even for equal signatures.
theorem listed (src : Pass.Source g c h q xs)
    (load : SourceSem.load g c.model = .ready ctx starts)
    (done : Pass.Finished base xs (globals h.items) last) (all : All ctx base xs)
    {a : Pass.Entry} (mem : a ∈ xs) :
    ∃ left right prior code, xs = left ++ a :: right ∧ Pass.Built base left prior ∧
      Compiled ctx prior a code ∧ Pass.Listed ctx xs last a prior (a.code code) := by
  obtain ⟨fn,sig,fee,left,right,prior,split,built,lookup⟩ := Pass.aligned src load done mem
  obtain ⟨code,proof⟩ := all _ _ _ _ split built
  have hit := Leaf.resolved proof.hit
  exact ⟨left,right,prior,code,split,built,proof,fn,sig,fee,hit,rfl,lookup.trans hit⟩

-- Expose the selected declaration as well as the application term. No
-- helper or actual derivation is supplied by the caller. Each argument
-- descends with the full caller prefix, including later declarations.
theorem invoke {mode : Mode} {env table pre l s ρ v fee d w flat}
    {u : Leaf.Site} {n m : Nat} (lib : Prefix ctx l env table pre)
    (fields : mode.accepts env.fields env.receiver)
    (lex : Lex.resolve (n+1) env false u.expr = some v)
    (cost : measure table (m+1) false flat u.expr = some fee)
    (seed : Runtime mode env.vars ctx l s ρ) (room : fee.height ≤ d+1) (safe : w ≠ some .nat) :
    ∃ a prior t, a ∈ pre ∧ Linked a u ctx env table prior l ∧
      Invocation mode env.vars ctx prior l a u d w v.kind fee t := by
  obtain ⟨_,a,_,prior,split,_,_,_,link⟩ := lib.select (u := u) lex
  obtain ⟨t,ok⟩ := invokeAt link fields lex cost (fun _ _ => recursive lib) seed room safe
  exact ⟨a,prior,t,by rw [split]; simp,link,ok⟩

end B1.V1.Receiver.Free
