import ReceiverStage
import PassFinish

namespace B1.V1.Receiver
open Surface F0029 Strict

variable {g : Graph} {c : _root_.Scope.Invocation} {h : Header} {q : Candidate}
  {cs : Columns} {base l : Machine.Layout} {ctx : SourceSem.Ctx} {starts}
  {f fn : FnItem} {u : Use} {p : Input} {xs : List Pass.Entry}

-- Action bodies have no parameters. Later receiver methods may be
-- installed without changing the free function list or any field.
def actionLayout (l : Machine.Layout) (methods : List Machine.Function) :=
  ({l with methods} : Machine.Layout).scope [] []

theorem Schema.after (a : Schema cs ctx base) (built : Pass.Built base xs l) :
    Schema cs ctx l := by
  induction built with
  | empty => exact a
  | add _ _ _ ih => exact ⟨ih.nonempty,ih.unique,ih.owner,ih.source,ih.fields,
      ih.columns,ih.outer,ih.typed⟩

structure Written (cs : Columns) (h : Header) (ctx : SourceSem.Ctx)
    (f fn : FnItem) (u : Use) (p : Input) : Prop where
  inside : Inside h f u
  next : ctx.frame.next = f
  helper : fn ∈ globals h.items
  name : u.id.text = fn.name.text
  params : ∃ ps, fn.params = p.param :: ps
  kind : Lex.scalar p.ty = some .int
  lexical : ∃ refs, Lex.resolve 124 (reading cs ctx) false u.arg = some ⟨.int,refs⟩

-- Tie the child to the first entry of the compiled parameter list.
-- Replaying a different formal of the same type cannot establish this.
private theorem parameter {a : Pass.Entry} {prior : Machine.Layout} {code}
    (r : Pass.Recorded a) (leaf : Leaf.Covered a.fn.body) (clean : Pass.Clean prior)
    (compiled : Machine.resolveValue prior false a.fn = some code)
    (room : a.size.height ≤ 256 ∧ 2 * a.size.expanded + 12 ≤ SourceSem.budget)
    (ctx : SourceSem.Ctx) (params : ∃ ps, a.fn.params = p.param :: ps)
    (kind : Lex.scalar p.ty = some .int) :
    Lex.allowed p.id.text = true ∧ ∃ ps, code.params = p.formal :: ps := by
  obtain ⟨_,vs,args⟩ := Pass.parameterWitness r.params
  have names := Option.some.inj (args.formals.symm.trans r.params)
  obtain ⟨_,_,_,read,_⟩ := (r.valid leaf clean).compile args ctx (fun _ => none)
    room.1 (n := SourceSem.budget) (by change 2 * a.size.expanded ≤ _; have := room.2; omega)
    0 (fun _ => none)
  rw [names] at read
  cases Option.some.inj (compiled.symm.trans (Leaf.resolved read))
  obtain ⟨ps,eq⟩ := params
  have formals := r.params
  rw [eq,Input.param,List.mapM_cons] at formals
  simp only [Pass.formal,bind,Option.bind_eq_some_iff,Option.pure_def,guard_ok,
    Option.some.injEq] at formals
  obtain ⟨_,⟨_,legal,k,ty,rfl⟩,tail,_,cols⟩ := formals
  cases Option.some.inj (ty.symm.trans kind)
  refine ⟨legal,formalHints tail,?_⟩
  rw [← cols]
  rfl

def AtSite (g : Graph) (c : _root_.Scope.Invocation) (h : Header) (q : Candidate)
    (cs : Columns) (ctx : SourceSem.Ctx) (base : Machine.Layout)
    (f fn : FnItem) (u : Use) (p : Input) :=
  Written cs h ctx f fn u p ∧
  ∃ xs last a prior code size,
    Pass.Source g c h q xs ∧ Pass.Finished base xs (globals h.items) last ∧
    a ∈ xs ∧ a.fn = fn ∧ Pass.Listed ctx xs last a prior code ∧
    (∃ ps, code.params = p.formal :: ps) ∧
    SourceSem.function? ctx u.id.text = some fn ∧
    Budget (Pass.table xs) f u a.size size ∧
    ∀ methods, let layout := actionLayout last methods
      layout.functions.find? (·.key == u.id.text) = some code ∧
      ∃ t, Staged cs ctx layout u p size t

-- Production first pass and final reorder for an all-leaf table.
theorem ordered (formed : Formed g c h q) (bound : Within q.cost)
    (clean : Pass.Clean base) (empty : base.functions = [])
    (leaves : ∀ f ∈ globals h.items, Leaf.Covered f.body) (ctx : SourceSem.Ctx) :
    ∃ xs last, Pass.Source g c h q xs ∧ Pass.Finished base xs (globals h.items) last := by
  obtain ⟨entries,src⟩ := Pass.source formed
  have covered (a : Pass.Entry) (mem : a ∈ entries) : Leaf.Covered a.fn.body :=
    leaves _ (by rw [← src.original]; exact List.mem_map_of_mem mem)
  obtain ⟨_,_,built⟩ := src.buildLeaves bound (List.append_nil entries).symm covered ctx clean empty
  obtain ⟨last,done⟩ := Pass.finish src clean empty built.compile
  exact ⟨entries,last,src,done⟩

theorem atSite (formed : Formed g c h q) (bound : Within q.cost)
    (ready : SourceSem.load g c.model = .ready ctx starts)
    (a : Schema cs ctx base) (clean : Pass.Clean base) (empty : base.functions = [])
    (leaves : ∀ decl ∈ globals h.items, Leaf.Covered decl.body)
    (w : Written cs h ctx f fn u p) (ih : Derives u.arg) :
    AtSite g c h q cs ctx base f fn u p := by
  obtain ⟨entries,last,src,done⟩ := ordered formed bound clean empty leaves ctx
  have member := w.helper
  rw [← src.original] at member
  obtain ⟨entry,mem,eq⟩ := List.mem_map.mp member
  obtain ⟨_,_,prior,code,_,prev,hit,key,present⟩ := done.built.origin mem
  have listed := src.listed ready done mem hit key present
  have name : u.id.text = entry.key := by rw [Pass.Entry.key,eq,w.name]
  obtain ⟨legal,ps⟩ := parameter (src.ordered.mem mem) (eq.symm ▸ leaves fn w.helper) prev.clean hit
    (src.room bound mem) ctx (p := p) (eq.symm ▸ w.params) w.kind
  obtain ⟨size,room⟩ := w.inside.budget formed bound src.charges
    (fee := entry.size) (by rw [name]; exact listed.cost)
  refine ⟨w,entries,last,entry,prior,code,size,src,done,mem,eq,listed,ps,
    by rw [name,listed.original,eq],room,?_⟩
  intro methods
  have b := a.after done.built
  have layout : Schema cs ctx (actionLayout last methods) :=
    ⟨b.nonempty,b.unique,b.owner,b.source,b.fields,b.columns,b.outer,b.typed⟩
  obtain ⟨_,lex⟩ := w.lexical
  exact ⟨by rw [name]; exact listed.found,
    stageFirst layout ⟨done.built.clean.tags,done.built.clean.constants,done.built.clean.ranges⟩
      legal w.kind ih lex room⟩

end B1.V1.Receiver
