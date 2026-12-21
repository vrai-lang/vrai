import PredicateTable
import PredicateInput

namespace B1.V1.Methods
open Surface F0029 Receiver SetupProof Actions

variable {g : Graph} {c : _root_.Scope.Invocation} {h : Header} {q : Candidate}
  {ctx : SourceSem.Ctx} {f : FnItem} {last : Machine.Layout} {u : Frame.Input}
  {p : Machine.Program} {ms : List Machine.Function} {x y : Machine.Step}

def program (h : Header) (last : Machine.Layout) (ms : List Machine.Function)
    (x y : Machine.Step) : Machine.Program :=
  ⟨last.owner,packed (columns h.state),x,y,[],last.functions,B0.roots ms,generated h.state,
    last.constants,ms,last.ranges⟩

private theorem ok_bind {a : α} {k : α → Pass.Run β} : (Except.ok a >>= k) = k a := rfl
private theorem need_some {e x} : Machine.need (α := α) e (some x) = .ok x := rfl

-- The loop result is the entire layout with just methods changed.
-- In particular the global functions used by actions have not moved.
theorem finish (pass : forIn h.methods last B0.methodStep = .ok (unscoped last ms))
    (empty : ∀ l, forIn h.methods [] (extra u l) = .ok [])
    (present : u.invs.isEmpty = false)
    (i : select h u.init.member.text = some ctx.frame.init)
    (j : select h u.next.member.text = some ctx.frame.next)
    (ip : ctx.frame.init.params = []) (jp : ctx.frame.next.params = [])
    (first : Start (columns h.state) ctx (unscoped last ms) [] ctx.frame.init x)
    (second : Transition (columns h.state) ctx (unscoped last ms) [] ctx.frame.next y) :
    Pass.remaining u h.methods last (packed (columns h.state)) (generated h.state) =
      .ok (program h last ms x y) := by
  unfold Pass.remaining
  rw [pass,ok_bind]
  dsimp only
  erw [empty (unscoped last ms),ok_bind]
  unfold select at i j
  simp only [i,j,ip,jp,bind,Option.bind_some,List.isEmpty_nil,guard,ite_true,
    Option.pure_def,first.read,second.read,need_some,present,Bool.not_false,
    Bool.or_true,Bool.true_or]
  rfl

private theorem unchanged {base : Machine.Layout} {xs}
    (built : Pass.Built base xs last) :
    last.methods = base.methods ∧ last.owner = base.owner := by
  induction built with
  | empty => exact ⟨rfl,rfl⟩
  | add _ _ _ ih => exact ih

-- Retain the pre-method layout, both loops and both runBlock readings.
-- References have not been traversed or reordered here.
structure Resolved (h : Header) (ctx : SourceSem.Ctx) (u : Frame.Input)
    (last : Machine.Layout) (p : Machine.Program) : Prop where
  owner : last.owner = h.state.name.text
  methods : forIn h.methods last B0.methodStep = .ok (unscoped last p.methods)
  helpers : ∀ l, forIn h.methods [] (extra u l) = .ok []
  order : Sequence (columns h.state) ctx last [] (predicates h) p.methods
  unique : ((predicates h).map (·.name.text)).Nodup
  init : Start (columns h.state) ctx (unscoped last p.methods) [] ctx.frame.init p.init
  next : Transition (columns h.state) ctx (unscoped last p.methods) [] ctx.frame.next p.next
  exactPlan : p = program h last p.methods p.init p.next
  remaining : Pass.remaining u h.methods last (packed (columns h.state)) (generated h.state) = .ok p

theorem Resolved.table (r : Resolved h ctx u last p) :
    p.methods.map Machine.Function.key = (predicates h).map (·.name.text) ∧
    (p.methods.map Machine.Function.key).Nodup ∧
    p.predicates = p.methods.map (fun d => (d.key,d.body)) ∧
    Nonempty (Machine.Evidence (Machine.Method p.state) p.methods) := by
  have roots : p.predicates = B0.roots p.methods := congrArg Machine.Program.predicates r.exactPlan
  have state : p.state = packed (columns h.state) := congrArg Machine.Program.state r.exactPlan
  rw [state,r.order.keys]
  exact ⟨rfl,r.unique,roots.trans r.order.bodies,r.order.evidence⟩

theorem Resolved.lookup (r : Resolved h ctx u last p) (mem : f ∈ predicates h) :
    ∃ before after t, p.methods = before ++ entry f t :: after ∧
      Direct (columns h.state) ctx (unscoped last before) f t ∧
      p.methods.find? (·.key == f.name.text) = some (entry f t) ∧
      p.predicates.lookup f.name.text = some t ∧
      ∀ ref : Frame.Ref, ref.owner.text = h.state.name.text →
        ref.member.text = f.name.text → p.lookup ref = some t := by
  obtain ⟨before,after,t,split,d,hit,find⟩ := r.order.lookup r.unique mem
  have roots : p.predicates = B0.roots p.methods := congrArg Machine.Program.predicates r.exactPlan
  have owner : p.owner = last.owner := congrArg Machine.Program.owner r.exactPlan
  refine ⟨before,after,t,split,d,hit,by rw [roots,find],?_⟩
  intro ref o k
  simp [Machine.Program.lookup,o,owner,r.owner,k,roots,find]

def Inline (g : Graph) (c : _root_.Scope.Invocation) (h : Header) (q : Candidate)
    (ctx : SourceSem.Ctx) (u : Frame.Input) (p : Machine.Program) : Prop :=
  Machine.resolveInline h.items u = .ok p ∧
  ∃ xs last, Pass.Source g c h q xs ∧
    Pass.Finished (base h.state) xs (globals h.items) last ∧ Resolved h ctx u last p

theorem resolve {starts}
    (s : Formed g c h q) (bound : Within q.cost)
    (load : SourceSem.load g c.model = .ready ctx starts)
    (crossed : Crossed g c h ctx u) :
    ∃ p, Inline g c h q ctx u p := by
  obtain ⟨xs,last,src,done,eq,i,j,ip,jp,actions⟩ := fromFrame s bound load crossed
  have all := available s bound load crossed done
  obtain ⟨ms,pass,seq,empty⟩ := loop s crossed.aligned all (fs := h.methods) (fun _ m => m) []
  obtain ⟨noMethods,owner⟩ := unchanged done.built
  have start : unscoped last [] = last := by
    change last.methods = [] at noMethods
    rw [← noMethods]; rfl
  rw [byKind s] at seq
  rw [start,List.nil_append] at pass
  obtain ⟨x,y,first,second⟩ := actions ms []
  have remaining := finish pass empty (requestsPresent s crossed) i j ip jp first second
  have nd : (h.methods.map (·.name.text)).Nodup :=
    of_decide_eq_true (Bool.and_eq_true_iff.mp (namesOf s).methods).2
  have unique : ((predicates h).map (·.name.text)).Nodup :=
    nd.sublist (List.Sublist.map _ List.filter_sublist)
  exact ⟨_,eq.trans remaining,xs,last,src,done,owner,pass,empty,seq,unique,
    first,second,rfl,remaining⟩

end B1.V1.Methods
