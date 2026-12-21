import PassBudget

namespace B1.V1.Pass
open Surface F0029

-- The table at a cut is independently reproducible by charging
-- precisely the preceding original bodies, newest entry first.
theorem Ordered.charge {xs pre : List Entry} (ord : Ordered pre xs) :
    chargeHelpers (xs.map Entry.fn) (table pre) = some (table (pre ++ xs)) := by
  induction xs generalizing pre with
  | nil => simp [chargeHelpers]
  | cons a xs ih =>
    obtain ⟨⟨r,before⟩,more⟩ := ord.head
    have sized := r.size
    rw [before.prices] at sized
    rw [List.map_cons,chargeHelpers]
    simp only [sized,bind,Option.bind_some]
    have later := ih more
    rw [List.append_assoc,List.singleton_append] at later
    have eq : table (pre ++ [a]) = (a.fn.name.text,a.size) :: table pre := by
      simp [table,Entry.charge,Entry.key]
    rw [eq] at later
    exact later

-- The external view uses only original syntax for the cut. All
-- intermediate tables, resolved declarations and costs are outputs.
def AtTail (g : Graph) (c : Scope.Invocation) (h : Header) (q : Candidate)
    (ctx : SourceSem.Ctx) (base : Machine.Layout) (previous : List FnItem)
    (f : FnItem) (u : Leaf.Site) (sp : Span) :=
  f.body = .mk [] u.expr sp ∧
  ∃ pre b rest l a prior qs,
    Source g c h q (pre ++ b :: rest) ∧ pre.map Entry.fn = previous ∧ b.fn = f ∧
    first base previous = .ok (l,[]) ∧ Built base pre l ∧
    chargeHelpers previous [] = some b.table ∧
    Prepared base l ctx pre b a u prior qs ∧
    ∃ more, q.reading.uses = pre.flatMap Entry.uses ++
      (⟨.helper,u.id.span,a.signature.1⟩ :: more)

theorem atTail {g c h q ctx starts base previous f after u sp}
    (formed : Formed g c h q) (bound : Within q.cost)
    (ready : SourceSem.load g c.model = .ready ctx starts)
    (clean : Clean base) (empty : base.functions = [])
    (cut : globals h.items = previous ++ f :: after)
    (leaves : ∀ decl ∈ previous, Leaf.Covered decl.body)
    (tail : f.body = .mk [] (Leaf.Site.expr u) sp)
    (slice : ∀ arg ∈ u.args, Flat.Slice (SourceSem.argValue arg)) :
    AtTail g c h q ctx base previous f u sp := by
  obtain ⟨xs,s⟩ := source formed
  obtain ⟨pre,ys,split,old,rest⟩ := List.map_eq_append_iff.mp (s.original.trans cut)
  obtain ⟨b,rs,rfl,eq,_⟩ := List.map_eq_cons_iff.mp rest
  subst xs
  have covered (a : Entry) (mem : a ∈ pre) : Leaf.Covered a.fn.body :=
    leaves a.fn (old ▸ List.mem_map.mpr ⟨a,mem,rfl⟩)
  obtain ⟨l,pass,built⟩ := s.buildLeaves bound rfl covered ctx clean empty
  obtain ⟨a,prior,qs,result⟩ := prepare s bound ready rfl built
    (by rw [eq]; exact tail) (fun a mem _ => covered a mem) slice
  rw [old] at pass
  have priorCost := s.ordered.left.charge
  have before := (s.ordered pre b rs rfl).2.prices
  rw [List.nil_append] at before
  rw [old,List.nil_append,← before] at priorCost
  refine ⟨tail,pre,b,rs,l,a,prior,qs,s,old,eq,pass,built,priorCost,result,?_⟩
  obtain ⟨more,uses⟩ := s.uses
  obtain ⟨actuals,span⟩ := result.use.span
  simp only [uses,List.flatMap_append,List.flatMap_cons,span,List.append_assoc,List.cons_append]
  exact ⟨_,rfl⟩

end B1.V1.Pass
