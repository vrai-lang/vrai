import ActionSelect

namespace B1.V1.Actions
open Surface F0029 Receiver Strict SetupProof

variable {g : Graph} {c : _root_.Scope.Invocation} {h : Header} {q : Candidate}
  {f : FnItem} {env : Lex.Env} {ctx : SourceSem.Ctx} {l : Machine.Layout}

variable {hs : List Machine.Helper} {xs : List Pass.Entry} {ms : List Machine.Function}
  {cs : Columns} {recv : Bool}

-- The layout passed to runBlock has the method table but is unscoped.
-- Applying scope [] [] here is exactly the actionLayout in production.
def unscoped (l : Machine.Layout) (ms : List Machine.Function) : Machine.Layout :=
  {l with methods := ms}

theorem declaration {step ss e p}
    (decl : Decl h f recv) (owner : l.owner = h.state.name.text) (body : f.body = .mk ss e p)
    (read : readBody hs recv (actionLayout l ms) ss e = some step) :
    Machine.runBlock (unscoped l ms) hs recv l.owner f =
      some ⟨f.name.text,[],step⟩ := by
  have params : Machine.parameters (unscoped l ms) [] = some [] := rfl
  rw [Machine.runBlock,decl.action,decl.ret,owner,decl.types,decl.spec,decl.self,
    decl.params,params,body]
  rw [show (some h.state.name.text == some h.state.name.text) = true by simp]
  change (readBody hs recv (actionLayout l ms) ss e >>= fun s =>
    some (Machine.Helper.mk f.name.text [] s)) = _
  rw [read]; rfl

structure Start (cs : Columns) (ctx : SourceSem.Ctx) (l : Machine.Layout)
    (hs : List Machine.Helper) (f : FnItem) (step : Machine.Step) : Prop where
  read : Machine.runBlock l hs false l.owner f = some ⟨f.name.text,[],step⟩
  evidence : Nonempty (Machine.Body (fun _ => none) step (packed cs))
  run : ∀ depth, Agrees cs ctx (SourceSem.runBody ctx none f)
    (step.run depth (fun _ => none))

structure Transition (cs : Columns) (ctx : SourceSem.Ctx) (l : Machine.Layout)
    (hs : List Machine.Helper) (f : FnItem) (step : Machine.Step) : Prop where
  read : Machine.runBlock l hs true l.owner f = some ⟨f.name.text,[],step⟩
  evidence : Nonempty (Machine.Body (Machine.Context.receiver (packed cs)) step (packed cs))
  run : ∀ σ : State cs, Receiver.Matches σ → ∀ depth,
    Agrees cs ctx (SourceSem.runBody ctx (some (record ctx.frame.state.name.text σ)) f)
      (step.run depth (ambient σ))

theorem start (s : Formed g c h q) (bound : Within q.cost)
    (pick : select h h.init = some f)
    (clean : Pass.Clean (actionLayout l ms))
    (a : World (columns h.state) ctx (actionLayout l ms) (locals h false) (prices h) xs) :
    ∃ step, Start (columns h.state) ctx (unscoped l ms) hs f step := by
  obtain ⟨decl,e,p,v,body,lex⟩ := initialRead s pick
  obtain ⟨z,fields,ranges,roots,fee,bounds,mem⟩ :=
    budget s bound (List.mem_of_find?_eq_some pick)
  rw [bodySize,decl.action] at fee
  obtain ⟨step,read,ev,run⟩ :=
    initBody (hs := hs) (assembled s) a clean rfl rfl body lex fee bounds mem
  exact ⟨step,declaration decl a.owner.symm body read,ev,run⟩

theorem transition (s : Formed g c h q) (bound : Within q.cost)
    (pick : select h h.next = some f)
    (clean : Pass.Clean (actionLayout l ms))
    (a : World (columns h.state) ctx (actionLayout l ms) (locals h true) (prices h) xs) :
    ∃ step, Transition (columns h.state) ctx (unscoped l ms) hs f step := by
  obtain ⟨decl,v,lex⟩ := nextRead s pick
  obtain ⟨z,fields,ranges,roots,fee,bounds,mem⟩ :=
    budget s bound (List.mem_of_find?_eq_some pick)
  rw [bodySize,decl.action] at fee
  cases body : f.body with
  | mk ss e p =>
    obtain ⟨step,read,ev,run⟩ :=
      nextBody (hs := hs) (assembled s) a clean rfl rfl body lex fee bounds mem
    exact ⟨step,declaration decl a.owner.symm body read,ev,run⟩

end B1.V1.Actions
