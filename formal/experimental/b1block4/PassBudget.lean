import PassSite

namespace B1.V1.Pass
open Surface F0029

-- A tail expression in an empty statement list starts at the full
-- expression reader depth. evalBlock has already spent one source tick.
def Entry.caller (b : Entry) (l : Machine.Layout) (ctx : SourceSem.Ctx)
    (env : SourceSem.Env) (ρ : TypedTLA.ValEnv) (n depth : Nat) (δ : Machine.Calls) :
    Leaf.Caller :=
  ⟨⟨ctx,env,n,depth,δ⟩,b.locals,l.scope b.fn.params (formalHints b.params),false,255,ρ⟩

variable {g : Graph} {c : Scope.Invocation} {h : Header} {q : Candidate}
    {xs pre rest : List Entry} {base l : Machine.Layout} {ctx : SourceSem.Ctx} {starts}
    {b a : Entry} {u : Leaf.Site} {sp : Span} {qs : List Size}

structure Descent (parent child : Size) : Prop where
  smaller : child.height < parent.height ∧ child.expanded < parent.expanded ∧
    child.nodes < parent.nodes
  reader : child.height ≤ 256
  evaluator : ∀ n, 2 * parent.expanded + 12 ≤ n + 2 → 2 * child.expanded + 12 ≤ n + 1
  fixed : 2 * child.expanded + 12 ≤ 510 + 1

theorem Use.descend (ref : Use b a u qs) (reader : b.size.height ≤ 256)
    (run : 2 * b.size.expanded + 12 ≤ SourceSem.budget) :
    Descent b.size (callSize a.size qs) := by
  rw [ref.body] at reader run ⊢
  generalize callSize a.size qs = x at reader run ⊢
  constructor
  all_goals
    simp only [SourceSem.budget,node,maxOf,List.map_cons,List.map_nil,List.foldr_cons,
      List.foldr_nil,List.sum_cons,List.sum_nil] at *
    omega

-- The declaration bound comes from the earlier root. At the use we
-- descend from the caller root and can further budget every argument.
structure Prepared (base l : Machine.Layout) (ctx : SourceSem.Ctx) (pre : List Entry)
    (b a : Entry) (u : Leaf.Site) (prior : Machine.Layout) (qs : List Size) : Prop where
  origin : ∃ left right, pre = left ++ a :: right ∧ Built base left prior
  valid : Leaf.Valid (a.decl prior)
  link : ∀ env ρ n depth δ, Leaf.Link (b.caller l ctx env ρ n depth δ) (a.decl prior) u
  use : Use b a u qs
  declaration : a.size.height ≤ 256 ∧ 2 * a.size.expanded + 12 ≤ SourceSem.budget
  enclosing : b.size.height ≤ 256 ∧ 2 * b.size.expanded + 12 ≤ SourceSem.budget
  descent : Descent b.size (callSize a.size qs)
  execution : 2 * a.size.expanded + 12 ≤ 510 ∧
    ∀ x ∈ qs, x.height ≤ 255 ∧ 2 * x.expanded + 12 ≤ 510

theorem prepare (s : Source g c h q xs) (bound : Within q.cost)
    (ready : SourceSem.load g c.model = .ready ctx starts)
    (split : xs = pre ++ b :: rest) (built : Built base pre l)
    (tail : b.fn.body = .mk [] u.expr sp)
    (covered : ∀ a ∈ pre, a.key = u.id.text → Leaf.Covered a.fn.body)
    (slice : ∀ arg ∈ u.args, Flat.Slice (SourceSem.argValue arg)) :
    ∃ a prior qs, Prepared base l ctx pre b a u prior qs := by
  have ⟨r,before⟩ := s.ordered pre b rest split
  have ord := s.ordered
  have uniq := s.unique
  rw [split] at ord uniq
  rw [List.nil_append] at before
  rw [List.map_append] at uniq
  have nd := (List.nodup_append.mp uniq).1
  obtain ⟨a,mem,qs,ref⟩ := site r before ord.left nd tail slice
  obtain ⟨left,right,prior,eq,earlier,hit⟩ := built.lookup nd mem
  have amem : a ∈ xs := by rw [split]; exact List.mem_append_left _ mem
  have checked := s.ordered.mem amem
  have decl := s.room bound amem
  have parent := s.room bound (a := b) (by rw [split]; simp)
  have child := ref.descend parent.1 parent.2
  refine ⟨a,prior,qs,⟨left,right,eq,earlier⟩,checked.valid (covered a mem ref.name.symm)
    earlier.clean,?_,ref,decl,parent,child,Strict.call_room child.reader child.fixed⟩
  intro env ρ n depth δ
  refine ⟨by rw [ref.name]; exact checked.ordinary,ref.name,?_,?_,?_⟩
  · change SourceSem.ctorCall? ctx [u.id] = none
    rw [SourceSem.ctorCall?,(s.functions ready).2]
    rfl
  · rw [ref.name]; exact s.lookup ready amem
  · rw [ref.name]; exact hit

end B1.V1.Pass
