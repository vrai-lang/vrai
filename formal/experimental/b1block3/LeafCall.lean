import LeafEvidence
import ScalarRoom

namespace B1.V1.Leaf
open Surface F0029 Strict

structure Site where
  id : Ident
  path : Span
  head : Span
  span : Span
  args : List Arg

def Site.expr (u : Site) : Expr :=
  .mk (.call (.mk (.path ⟨[u.id],u.path⟩) u.head) u.args) u.span

-- No compiled term or success witness is supplied. The worklist must
-- identify the same source entry and its compilation in the prior layout.
structure Link (p : Caller) (d : Declaration) (u : Site) : Prop where
  ordinary : u.id.text ≠ "maps" ∧ u.id.text ≠ "Some"
  name : u.id.text = d.fn.name.text
  ctor : SourceSem.ctorCall? p.atCall.ctx [u.id] = none
  source : SourceSem.function? p.atCall.ctx u.id.text = some d.fn
  entry : p.layout.functions.find? (·.key == u.id.text) = Machine.resolveValue d.prior false d.fn

def Result (p : Caller) (d : Declaration) (u : Site) (want : Option Machine.Shape) :=
  ∃ f t, Machine.scopedValue d.prior false d.fn = some f ∧
    p.layout.functions.find? (·.key == u.id.text) = some f ∧
    Machine.applyFn (Machine.visit p.visits) p.layout p.recv (Flat.names p.env.vars)
      f u.args = some t ∧
    Machine.visit (p.visits+1) p.layout p.recv (Flat.names p.env.vars) want u.expr = some t ∧
    Flat.Evidence p.env.vars d.kind t ∧
    (∀ Γ, InScope p.env.vars Γ → ∃ v : Machine.Value Γ t d.result,
      Machine.infer Γ t = some ⟨_,v⟩) ∧
    Related d.kind (SourceSem.eval (p.atCall.fuel+1) p.atCall.ctx p.atCall.env u.expr)
      (t.evalIn p.atCall.depth p.atCall.calls p.values)

variable {p : Caller} {d : Declaration} {u : Site} {table flat m qs} {want : Option Machine.Shape}

private theorem charges {env ps es} (inputs : Inputs env table flat m ps es qs) :
    es.mapM (m := Option) (fun
      | .mk none a => measure table m false flat a
      | _ => none) = some qs := by
  induction inputs with
  | nil => rfl
  | cons _ _ _ _ cost _ ih =>
    rw [List.mapM_cons]
    simp [cost,ih]

theorem measured (inputs : Inputs p.env table flat m d.fn.params u.args qs)
    (lookup : table.lookup u.id.text = some d.cost) :
    measure table (m+1) false flat u.expr = some (callSize d.cost qs) := by
  rw [Site.expr,measure]
  simp only [lookup,bind,Option.bind_some,Option.pure_def]
  erw [charges inputs]
  rfl

theorem call (valid : Valid d) (link : Link p d u) (aligned : p.Aligned)
    (inputs : Inputs p.env table flat m d.fn.params u.args qs)
    (hd : d.cost.height ≤ 256) (read : (callSize d.cost qs).height ≤ p.visits+1)
    (run : 2 * (callSize d.cost qs).expanded + 12 ≤ p.atCall.fuel+1)
    (scalar : want ≠ some .nat) : Result p d u want := by
  obtain ⟨bodyRoom,room⟩ := call_room read run
  obtain ⟨as,ps,es,args⟩ := inputs.build aligned room
  obtain ⟨us,vs,params,names,hints⟩ := inhabit args
  have bound : 2 * d.cost.expanded ≤ p.atCall.fuel := by omega
  have formals : Parameters d.fn.params us vs := ps.symm ▸ params
  obtain ⟨_,code,_,decl,proof,_⟩ :=
    valid.compile formals p.atCall.ctx p.values hd bound p.atCall.depth p.atCall.calls
  let f : Machine.Function := ⟨d.fn.name.text,formalHints (vars vs),d.result,code⟩
  let c : Call := ⟨u.id,u.path,u.head,u.span,d.fn,f,as,d.kind⟩
  have found : p.layout.functions.find? (·.key == u.id.text) = some f :=
    link.entry.trans (resolved decl)
  have tag : p.layout.tagFor u.id.text = none := by simp [Machine.Layout.tagFor,Typed.tags aligned]
  have selected : Selected p.atCall p.reader c :=
    ⟨link.ordinary,link.ctor,link.source,tag,found,ps,hints,valid.ret,valid.shape,
     fun a mem => (args a mem).ready,fun a => valid.distinct a⟩
  have full : Flat.Evidence p.env.vars d.kind c.term :=
    evidence (f := f) args aligned params (valid.distinct formals) names hints valid.shape proof
  have bodyOK : ∀ {us' vs'}, Parameters c.fn.params us' vs' →
      ∀ e, SourceSem.bindParams p.atCall.ctx ⟨[],none,[]⟩ c.fn.params us' = .ok e →
        e.self = none → Aligned (vars vs') e (entered p.values vs') →
        Related c.result (SourceSem.evalBlock p.atCall.fuel p.atCall.ctx e c.fn.body)
          (c.code.body.evalIn p.atCall.depth p.atCall.calls (entered p.values vs')) := by
    intro us' vs' actual e bind _ _
    obtain ⟨s,code',ok,decl',_,result⟩ := valid.compile actual p.atCall.ctx
      (stage p.values (saved vs')) hd bound p.atCall.depth p.atCall.calls
    cases SourceSem.Res.ok.inj (bind.symm.trans ok)
    have eq := congrArg Machine.Function.body (Option.some.inj (decl.symm.trans decl'))
    change code = code' at eq
    subst code'
    exact result
  obtain ⟨visit,related⟩ := Strict.call selected scalar (Typed.values aligned)
    (fun a mem xs _ => (args a mem).staged xs) bodyOK
  have same : u.expr = c.expr := by rw [Site.expr,es]; rfl
  refine ⟨f,c.term,decl,found,?_,?_,full,?_,?_⟩
  · rw [es]; exact (selected.read scalar).1
  · rw [same]; exact visit
  · intro Γ scope
    obtain ⟨v⟩ := full.get (Φ := Machine.Signatures.empty) scope valid.shape
    exact ⟨v,v.complete⟩
  · rw [same]; exact related

theorem root (valid : Valid d) (link : Link p d u) (aligned : p.Aligned)
    (inputs : Inputs p.env table flat m d.fn.params u.args qs)
    {fields ranges roots} (bounded : Within (total fields ranges roots))
    (decl : d.cost ∈ roots) (site : callSize d.cost qs ∈ roots)
    (visits : p.visits + 1 = 256) (fuel : p.atCall.fuel + 1 = SourceSem.budget)
    (scalar : want ≠ some .nat) : Result p d u want := by
  obtain ⟨read,run⟩ := root_room bounded site
  exact call valid link aligned inputs (root_room bounded decl).1
    (by rw [visits]; exact read) (by rw [fuel]; exact run) scalar

end B1.V1.Leaf
