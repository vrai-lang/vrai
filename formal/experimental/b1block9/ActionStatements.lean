import ActionReading

namespace B1.V1.Actions
open Surface F0029 Receiver Strict

variable {cs : Columns} {ctx : SourceSem.Ctx} {l : Machine.Layout} {env : Lex.Env}
  {table : Table} {pre : List Pass.Entry} {s : SourceSem.Env} {ρ : TypedTLA.ValEnv}
  {n m d fuel : Nat} {v : Lex.Value} {q : Size} {e : Expr}

def execute (ctx : SourceSem.Ctx) (ss : List Stmt) (tail : Expr) (j : Nat) (s : SourceSem.Env) :=
  SourceSem.runBlockWith ctx (SourceSem.eval j ctx) (fun r a => SourceSem.tyOf ctx j r.tys a)
    (SourceSem.run j ctx) s ss tail

def Sequence (cs : Columns) (ctx : SourceSem.Ctx) (l : Machine.Layout) (env : Lex.Env)
    (fuel : Nat) (next : Machine.Continue) (ss : List Stmt) (b : Expr) :=
  Emits (.method cs) cs ctx l env.vars fuel
    (Machine.statements true next ss l (Flat.names env.vars)) (execute ctx ss b)

variable {ss : List Stmt} {a b : Expr} {x : Ident} {i j k : Span} {next : Machine.Continue}

private theorem empty (bad : Bool) :
    Agrees cs ctx (.done [] bad) ([],bad) :=
  ⟨[],by simp,rfl,rfl⟩

private theorem requireStep
    (first : Emitted (.method cs) ctx l env.vars a .flag q 256 none t)
    (fee : measure table m false true a = some q) (bound : 2*q.expanded ≤ fuel)
    (rest : Sequence cs ctx l env fuel next ss b) :
    Sequence cs ctx l env fuel next (.require a i :: ss) b := by
  obtain ⟨u,hit,typed,go⟩ := rest
  have read : Machine.actionValue l true (Flat.names env.vars) a = some t :=
    ((scalar l fee).2 _ _).trans first.read
  refine ⟨.require t u,?_,?_,?_⟩
  · simp only [Machine.statements,read,hit,bind,Option.bind_some]; rfl
  · intro Γ scope
    obtain ⟨_,shape,ev,_⟩ := first.infer scope Machine.Signatures.empty
    cases Option.some.inj shape
    obtain ⟨body⟩ := typed scope
    exact ⟨.require ev body⟩
  · intro s ρ rel j h depth
    have seen := (first.uniform rel).run [] j (by omega) depth (fun _ => none)
    change Related .flag _ (t.eval depth ρ) at seen
    rw [execute,SourceSem.runBlockWith,Machine.Step.run]
    generalize SourceSem.eval j ctx s a = y, t.eval depth ρ = z at seen ⊢
    cases seen with
    | fault => exact empty true
    | ok same =>
      cases same with
      | flag f =>
        cases f
        · exact empty false
        · exact go rel j h depth

private theorem letStep (h : Runtime (.method cs) env.vars ctx l s ρ)
    (lib : Prefix ctx l env table pre)
    (lex : Lex.resolve n env false a = some v)
    (step : Lex.extend env.vars ⟨x.text,x.span,v.kind⟩ = some (⟨x.text,x.span,v.kind⟩ :: env.vars))
    (first : Emitted (.method cs) ctx l env.vars a v.kind q 256 none t)
    (fee : measure table m false true a = some q) (bound : 2*q.expanded ≤ fuel)
    (rest : Sequence cs ctx (push l x.text (Machine.hint l a))
      {env with vars := ⟨x.text,x.span,v.kind⟩ :: env.vars} fuel next ss b) :
    Sequence cs ctx l env fuel next (localLet x i j k a :: ss) b := by
  obtain ⟨u,hit,typed,go⟩ := rest
  obtain ⟨name,_⟩ := h.locals.variable (step_eq step).2
  refine ⟨_,bindRead lib name lex fee first.read hit,?_,?_⟩
  · intro Γ scope
    obtain ⟨_,shape,ev,_⟩ := first.infer scope Machine.Signatures.empty
    obtain ⟨body⟩ := typed (scope.under step shape)
    exact ⟨.letVal _ ev body⟩
  · intro s ρ rel n hn depth
    have val := first.uniform rel
    have seen := val.run [] n (by omega) depth (fun _ => none)
    change Related _ _ (t.eval depth ρ) at seen
    rw [execute,localLet,SourceSem.runBlockWith,Machine.Step.run]
    simp only [SourceSem.patternName,Option.any_none]
    generalize SourceSem.eval n ctx s a = y, t.eval depth ρ = z at seen ⊢
    cases seen with
    | fault => exact empty true
    | ok same => exact go (rel.enter step same (val.known n (by omega)) val.hint []) n hn depth

-- The walker pays only for action syntax. The scalar reader starts at
-- 256 even under a deeply nested choice. Reserve one tick at a record
-- leaf to go from run to eval.
structure Room (d fuel : Nat) (q : Size) : Prop where
  read : q.height ≤ 256
  walk : q.action ≤ d
  run : 2*q.expanded + 1 ≤ fuel

def Tail (cs : Columns) (ctx : SourceSem.Ctx) (table : Table) (pre : List Pass.Entry)
    (n m d fuel : Nat) (next : Machine.Continue) (b : Expr) : Prop :=
  ∀ {l env s ρ v q}, World cs ctx l env table pre → env.receiver = true →
    Runtime (.method cs) env.vars ctx l s ρ →
    Lex.resolve n env true b = some v → measure table m true true b = some q →
    Room d fuel q → Emits (.method cs) cs ctx l env.vars fuel
      (next l (Flat.names env.vars)) (fun j s => SourceSem.run j ctx s b)

private theorem smaller {a : Size} (room : Room d fuel (node [a])) :
    a.height ≤ 256 ∧ 2*a.expanded ≤ fuel := by
  obtain ⟨read,_,run⟩ := room
  simp only [node,maxOf,List.map_cons,List.map_nil,List.foldr_cons,List.foldr_nil] at read run
  omega

-- One induction for a method body and for any block inside a choice.
-- The continuation is valid in the final scope, including after any
-- number of shadows. The induction itself never branches on execution.
theorem statements (lex : Reading n env ss b)
    (a : World cs ctx l env table pre) (recv : env.receiver = true)
    (h : Runtime (.method cs) env.vars ctx l s ρ)
    {scan : Stmt → Option Size}
    (letFee : ∀ x i j k e, scan (localLet x i j k e) =
      (do return node [← measure table m false true e]))
    (guardFee : ∀ e sp, scan (.require e sp) =
      (do return node [← measure table m false true e]))
    {charges : List Size} (fees : ss.mapM scan = some charges)
    (tail : measure table m true true b = some q)
    (room : ∀ z ∈ charges ++ [q], Room d fuel z)
    (last : Tail cs ctx table pre n m d fuel next b) :
    Sequence cs ctx l env fuel next ss b := by
  induction lex generalizing l s ρ charges with
  | tail hit =>
    exact last a recv h hit tail (room _ (by simp))
  | @bind env e ss b i j k x u read step _ ih =>
    rw [List.mapM_cons,letFee] at fees
    simp only [bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at fees
    obtain ⟨_,⟨qe,fee,rfl⟩,_,prices,rfl⟩ := fees
    obtain ⟨hd,hn⟩ := smaller (room (node [qe]) (by simp))
    obtain ⟨_,first⟩ := Receiver.compile (mode := .method cs) a.lib a.fields read fee h hd (w := none) (by decide)
    have val := first.uniform h
    obtain ⟨_,_,seed⟩ := h.seed step (val.known fuel hn) val.hint
    have later := ih (a.under _ _) recv seed prices tail
      (fun z mem => room z (List.mem_cons_of_mem _ mem)) last
    exact letStep h a.lib read step first fee hn later
  | @guard env e ss b sp u read flag _ ih =>
    rw [List.mapM_cons,guardFee] at fees
    simp only [bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at fees
    obtain ⟨_,⟨qe,fee,rfl⟩,_,prices,rfl⟩ := fees
    obtain ⟨hd,hn⟩ := smaller (room (node [qe]) (by simp))
    obtain ⟨_,first⟩ := Receiver.compile (mode := .method cs) a.lib a.fields read fee h hd (w := none) (by decide)
    rw [flag] at first
    have later := ih a recv h prices tail (fun z mem => room z (List.mem_cons_of_mem _ mem)) last
    exact requireStep first fee hn later

theorem underMax {z : Size} {zs : List Size} (mem : z ∈ zs) (f : Size → Nat) :
    f z ≤ maxOf zs f := by
  induction zs with
  | nil => contradiction
  | cons x xs ih =>
    change f z ≤ max (f x) (maxOf xs f)
    rcases List.mem_cons.mp mem with rfl | later
    · exact Nat.le_max_left ..
    · exact Nat.le_trans (ih later) (Nat.le_max_right ..)

-- Outer runBody spends a source tick but calls statements directly.
-- An inner action block also spends a walker step.
theorem child {z zs} {inner : Bool}
    (room : Room (inner.toNat + d) (fuel+1) (node zs inner)) (mem : z ∈ zs) :
    Room d fuel z := by
  obtain ⟨hd,walk,run⟩ := room
  have := underMax mem Size.height
  have := underMax mem Size.action
  have := underMax mem Size.expanded
  simp only [node] at hd walk run
  constructor <;> omega

theorem sequence {p outer}
    (a : World cs ctx l env table pre) (recv : env.receiver = true)
    (h : Runtime (.method cs) env.vars ctx l s ρ)
    (lex : Lex.block (Lex.resolve n) env true (.mk ss b p) = some v)
    (fee : block (measure table m) true true outer (.mk ss b p) = some q)
    (room : Room ((!outer).toNat + d) (fuel+1) q)
    (last : Tail cs ctx table pre n m d fuel next b) :
    Sequence cs ctx l env fuel next ss b := by
  unfold block at fee
  dsimp only at fee
  simp only [bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at fee
  obtain ⟨_,_,_,prices,_,tail,rfl⟩ := fee
  exact statements (reading lex) a recv h (fun _ _ _ _ _ => rfl) (fun _ _ => rfl)
    prices tail (fun _ mem => child room mem) last

end B1.V1.Actions
