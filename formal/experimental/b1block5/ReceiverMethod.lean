import ReceiverLookup

namespace B1.V1.Receiver
open Surface F0029

def Use.site (u : Use) : Leaf.Site :=
  ⟨u.id,u.designator,u.head,u.call,.mk none u.arg :: u.rest⟩

-- An occurrence in the action, with a single reader result for every
-- possible input. Both the signature and the charge are from the pass.
structure Applied (cs : Columns) (ctx : SourceSem.Ctx) (l : Machine.Layout)
    (h : Header) (f fn : FnItem) (u : Use) (k : Lex.Kind) (size : Size)
    (t : Machine.Term) : Prop where
  inside : Inside h f u
  schema : Schema cs ctx l
  clean : Pass.Clean l
  bound : 2 * size.expanded ≤ 509
  descent : ∃ root, bodySize (prices h) f = some root ∧
    measure (prices h) 239 false true u.expr = some size ∧
    size.height + 4 ≤ root.height ∧ size.expanded + 4 ≤ root.expanded ∧
    root.height ≤ 256 ∧ 2 * root.expanded + 12 ≤ SourceSem.budget
  read : Machine.actionValue l true [] u.expr = some t
  proof : ∃ a prior, a.fn = fn ∧ Linked a u.site ctx (globalsEnv h cs) (prices h) prior l ∧
    Invocation (.method cs) [] ctx prior l a u.site 255 none k size t

def AppliedAt (g : Graph) (c : _root_.Scope.Invocation) (h : Header) (q : Candidate)
    (cs : Columns) (ctx : SourceSem.Ctx) (base : Machine.Layout)
    (f fn : FnItem) (u : Use) (k : Lex.Kind) : Prop :=
  ctx.frame.next = f ∧
  ∃ xs last, Pass.Source g c h q xs ∧ Pass.Finished base xs (globals h.items) last ∧
    ∀ methods, ∃ size t, Applied cs ctx (actionLayout last methods) h f fn u k size t

variable {g : Graph} {c : _root_.Scope.Invocation} {h : Header} {q : Candidate}
  {cs : Columns} {base l : Machine.Layout} {ctx : SourceSem.Ctx} {starts}
  {f fn : FnItem} {u : Use} {v : Lex.Value} {k size t}

theorem Applied.result (a : Applied cs ctx l h f fn u k size t)
    {σ : State cs} (ok : Matches σ) :
    Result (.method cs) [] ctx l (initial ctx σ) (ambient σ) u.expr k size t := by
  obtain ⟨_,_,_,_,call⟩ := a.proof
  exact call.uniform (a.schema.start a.clean.tags a.clean.constants ok).runtime

theorem insideCall (formed : Formed g c h q) (bound : Within q.cost)
    (ready : SourceSem.load g c.model = .ready ctx starts)
    (schema : Schema cs ctx base) (clean : Pass.Clean base) (empty : base.functions = [])
    (leaves : ∀ decl ∈ globals h.items, Leaf.Covered decl.body)
    (next : ctx.frame.next = f) (inside : Inside h f u)
    (member : fn ∈ globals h.items) (key : u.id.text = fn.name.text)
    (lex : Lex.resolve 125 (globalsEnv h cs) false u.expr = some v)
    (parts : ∀ arg ∈ u.site.args, Derives (SourceSem.argValue arg)) :
    AppliedAt g c h q cs ctx base f fn u v.kind := by
  obtain ⟨xs,last,src,done⟩ := ordered formed bound clean empty leaves ctx
  refine ⟨next,xs,last,src,done,?_⟩
  intro methods
  let layout := actionLayout last methods
  have b := schema.after done.built
  have a : Schema cs ctx layout :=
    ⟨b.nonempty,b.unique,b.owner,b.source,b.fields,b.columns,b.outer,b.typed⟩
  obtain ⟨entry,prior,_,eq,link⟩ := locate src bound ready done member
    (u := u.site) key (leaves fn member) (l := layout) rfl cs []
  have fees : chargeHelpers (globals h.items) [] = some (prices h) := by
    rw [prices,src.charges]; rfl
  obtain ⟨_,room⟩ := inside.budget formed bound fees (fee := entry.size) link.price
  obtain ⟨root,cost,_,body,paid,_,hd,hn,d,n⟩ := room.descent
  unfold SourceSem.budget at n
  obtain ⟨_,ok⟩ := a.inhabited
  have env : Pass.Clean layout :=
    ⟨done.built.clean.tags,done.built.clean.constants,done.built.clean.ranges⟩
  obtain ⟨term,proof⟩ := invoke link (by rfl) (n := 124) (v := v) lex
    (m := 238) (flat := true) (q := cost) paid parts
    (a.start env.tags env.constants ok).runtime (d := 255) (by omega) (w := none) (by decide)
  exact ⟨cost,term,inside,a,env,by omega,⟨root,body,paid,hd,hn,d,n⟩,proof.visit,
    entry,prior,eq,link,proof⟩

end B1.V1.Receiver
