import ReceiverLookup

namespace B1.V1.Receiver
open Surface F0029

-- The declaration prefix is shared by the lexical, cost and production
-- tables. Source evaluation always searches the *full* loaded frame.
-- A semantic derivation at each earlier cut justifies using its code.
def Prefix (ctx : SourceSem.Ctx) (l : Machine.Layout) (env : Lex.Env)
    (table : Table) (pre : List Pass.Entry) : Prop :=
  ∃ g c h q starts xs suffix base top,
    Pass.Source g c h q xs ∧ Within q.cost ∧
    SourceSem.load g c.model = .ready ctx starts ∧
    xs = pre ++ suffix ∧ Pass.Built base pre top ∧
    l.functions = top.functions ∧ env.helpers = Pass.signatures pre ∧
    table = Pass.table pre ∧ Free.All ctx base pre

variable {ctx : SourceSem.Ctx} {l : Machine.Layout} {env : Lex.Env}
    {table : Table} {pre : List Pass.Entry} {u : Leaf.Site}
    {n : Nat} {v : Lex.Value}

theorem Prefix.full {g c h q starts xs base last}
    (src : Pass.Source g c h q xs) (bound : Within q.cost)
    (load : SourceSem.load g c.model = .ready ctx starts)
    (built : Pass.Built base xs last) (same : l.functions = last.functions)
    (all : Free.All ctx base xs) (cs bs) :
    Prefix ctx l (globalsEnv h cs bs) (prices h) xs := by
  refine ⟨g,c,h,q,starts,xs,[],base,last,src,bound,load,(List.append_nil xs).symm,
    built,same,?_,by rw [prices,src.charges]; rfl,all⟩
  · have all := signatures (ys := xs.reverse)
      (fun _ mem => src.ordered.mem (List.mem_reverse.mp mem))
    unfold globalsEnv
    rw [← src.original,← List.map_reverse,all]
    rfl

-- Invert the successful lexical read, never a caller-nominated helper.
-- Actuals retain pre. Only the free body gets left, strictly shorter.
theorem Prefix.select (lib : Prefix ctx l env table pre)
    (lex : Lex.resolve (n+1) env false u.expr = some v) :
    ∃ left a right prior, pre = left ++ a :: right ∧ left.length < pre.length ∧
      Pass.Before left a ∧ Prefix ctx prior a.locals a.table left ∧
      Linked a u ctx env table prior l := by
  obtain ⟨g,c,h,q,starts,xs,suffix,base,top,src,bound,ready,eq,built,same,sigs,cost,all⟩ := lib
  rw [Leaf.Site.expr,Lex.resolve] at lex
  simp only [bind,Option.bind_eq_some_iff] at lex
  obtain ⟨sig,found,_⟩ := lex
  have key : sig.1.name = u.id.text := eq_of_beq (List.find?_some
    (p := fun b : Lex.Binder × List Lex.Kind => b.1.name == u.id.text) found)
  have member := List.mem_of_find?_eq_some found
  rw [sigs,Pass.signatures] at member
  obtain ⟨a,mem,rfl⟩ := List.mem_map.mp member
  have name : u.id.text = a.key := key.symm
  have here := List.mem_reverse.mp mem
  have full : a ∈ xs := by rw [eq]; exact List.mem_append_left _ here
  have unique := src.unique
  rw [eq,List.map_append] at unique
  obtain ⟨left,right,prior,split,earlier,entry⟩ :=
    built.lookup (List.nodup_append.mp unique).1 here
  have order := src.ordered
  rw [eq] at order
  obtain ⟨recorded,before⟩ := order.left left a right split
  rw [List.nil_append] at before
  obtain ⟨code,proof⟩ := all left a right prior split earlier
  refine ⟨left,a,right,prior,split,by rw [split]; simp,before,?_,recorded,
    name,?_,?_,found,?_,code,proof,?_⟩
  · refine ⟨g,c,h,q,starts,xs,a :: right ++ suffix,base,prior,src,bound,ready,
      by rw [eq,split,List.append_assoc],earlier,rfl,before.scope,before.prices,all.take split⟩
  · rw [SourceSem.ctorCall?,(src.functions ready).2]; rfl
  · rw [name]; exact src.lookup ready full
  · rw [cost,name]; exact Pass.prices (List.nodup_append.mp unique).1 here
  · rw [name,same,entry]; exact Leaf.resolved proof.hit

end B1.V1.Receiver
