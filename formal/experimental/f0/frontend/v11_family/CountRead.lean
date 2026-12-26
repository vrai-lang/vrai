import CountEval
import CountStatementV11
import FamilyRead
import V11StepQuote

/-!
# The bridge for a number as one command

`count_read p "graph.json" "model" "X" lo hi` takes a graph, the name of a model, the name of the constant that varies and its domain, and
nothing else. It declares:

- `p.graph`, the graph as it is in the file, and `p.owner`, the model that gives `X` its value;
- `p.context n`, what the reader makes of the number `n`, without its starts. It has two programs: `context.base` decides the states
  and the steps, and `table` is the same model loaded with its step properties. `p.start` is the index of `init` in both;
- `p.reads`: for each number of the domain, `readS` gives `p.context n` with the states that `init` returns, if it returns some;
- `p.described`: the claim describes the source in the same way for every number;
- `p.today`: at the number of the source, `readS` gives `p.context` too, on the graph as it is;
- `p.claimed`: `CountClaim` for the source, if `p.context n` starts and is safe for each number of the domain.

So what is left to prove mentions neither the source nor its names. No text of the program is guessed: `p.context` is the value that the
evaluation of the reader gives with `n` as a variable.
-/

namespace F0.V11.Count
open Surface NumberStatementV11 CountStatementV11 StepStatementV11
open SourceDraft (Setting Scope)
open F0.Loading (Pending)

/-- The same context, with the states that its two programs start in. -/
def started (s : StepContext) (vs ws : List V) : StepContext :=
  { s with
    context := { s.context with base := { s.context.base with starts := vs } }
    table := { s.table with starts := ws } }

/-- The action `init` returns these states, without a fault. -/
def Starts (p : Program) (init : Nat) (vs : List V) : Prop := run p.prog budget [] (.call init []) = .done vs false

/-- What the reader makes of the graph with each number of the domain, up to the runs of `init`. -/
def ReadsAs (g : Graph) (m o x : String) (lo hi : Int) (S : Int → StepContext) (init : Nat) : Prop :=
  ∀ n, lo ≤ n → n ≤ hi → ∀ v vs, Starts (S n).context.base init (v :: vs) → ∀ w ws, Starts (S n).table init (w :: ws) →
    readS (withNumber g o x n) m = .ok (started (S n) (compact (v :: vs)) (compact (w :: ws)))

/-- The source is described in the same way for every number. -/
def DescribedAs (g : Graph) (m o x : String) (scope : Scope) (constraints : List Setting) (properties : Option Listing)
    (pending : List Pending) (coverage : F0.Canonical.Coverage) : Prop :=
  ∀ n, describes (withNumber g o x n) m scope constraints properties coverage = true ∧
    SourceStatementV11.pendingOf (withNumber g o x n) m = pending

/-- Both programs start for the number `n`, and the model is safe, steps included. -/
def SafeFor (S : Int → StepContext) (init : Nat) (n : Int) : Prop :=
  ∃ v vs w ws, Starts (S n).context.base init (v :: vs) ∧ Starts (S n).table init (w :: ws) ∧
    (started (S n) (compact (v :: vs)) (compact (w :: ws))).Safe

/-- A model whose two programs are one text has one run of `init`. -/
theorem one_start {p : Program} {init : Nat} {vs ws : List V} {r : Except Refusal StepContext} {s : StepContext}
    (a : Starts p init vs) (b : Starts p init ws) (h : r = .ok (started s (compact vs) (compact vs))) :
    r = .ok (started s (compact vs) (compact ws)) := by
  injection a.symm.trans b with same
  subst same
  exact h

theorem describes_of {g m scope ks ps coverage} (d : describes g m scope ks ps coverage = true) :
    ∃ plan fs, Describes g m scope ks ps (SourceStatementV11.pendingOf g m) plan fs ∧ coverageOf plan = coverage := by
  unfold describes at d
  split at d
  · cases d
  rename_i plan fs p
  simp only [Bool.and_eq_true, decide_eq_true_eq] at d
  obtain ⟨⟨⟨om, ks⟩, cov⟩, l⟩ := d
  split at l
  · rename_i l' e
    exact ⟨plan, fs, ⟨p, prepare_source p, om, by simp only [SourceStatementV11.pendingOf, p], ks, of_decide_eq_true l ▸ e,
      prepare_reads p⟩, cov⟩
  · cases l

section
variable {g : Graph} {m o x : String} {lo hi : Int} {S : Int → StepContext} {init : Nat} {scope : Scope} {ks : List Setting}
  {ps : Option Listing} {pending : List Pending} {coverage : F0.Canonical.Coverage} {dl : Bool} {v : Expr}

theorem count_claim (natural : 0 ≤ lo) (inhabited : lo ≤ hi) (owned : ownerOf g m x = some o) (once : values g o x = [v])
    (reads : ReadsAs g m o x lo hi S init) (described : DescribedAs g m o x scope ks ps pending coverage)
    (covers : ∀ n, (S n).context.base.scope = coverage) (deadlock : ∀ n, (S n).context.base.deadlock = dl)
    (safe : ∀ n, lo ≤ n → n ≤ hi → SafeFor S init n) : CountClaim g m o x lo hi scope ks ps pending dl where
  natural := natural
  inhabited := inhabited
  owned := owned
  once := ⟨v, once⟩
  every n low high := by
    obtain ⟨_, _, _, _, a, b, ok⟩ := safe n low high
    obtain ⟨d, rfl⟩ := described n
    obtain ⟨plan, fs, d, covered⟩ := describes_of d
    exact ⟨plan, fs, d, _, ⟨reads n low high _ _ a _ _ b, (covers n).trans covered.symm⟩, deadlock n, ok⟩

/-- At the number of the source this is about today's reader and the graph as it is. -/
theorem today_of {n s v vs w ws} (is : values g o x = [.mk (.int n) s]) (low : lo ≤ n) (high : n ≤ hi)
    (reads : ReadsAs g m o x lo hi S init) (a : Starts (S n).context.base init (v :: vs)) (b : Starts (S n).table init (w :: ws)) :
    readS g m = .ok (started (S n) (compact (v :: vs)) (compact (w :: ws))) := by
  have := reads n low high v vs a w ws b
  rwa [withNumber_self is] at this

end

/-! ## The command -/

open Lean Meta Elab Command
open Family (declare evaluated graphAt scopeOfList)

/-- The hypotheses that a run of `init` gives some states, one for each program that the reader runs. -/
private structure Ran where
  prog : Lean.Expr
  init : Nat
  states : Lean.Expr
  start : Lean.Expr

/-- Evaluate `target` with a hypothesis for each run of `init` that it meets. -/
private partial def underStarts {α} (hooks : Hooks) (target : Lean.Expr) (state : IO.Ref State) (starts : List Start) (ran : List Ran)
    (fuel : Nat) (k : List Ran → Lean.Expr → Step → MetaM α) : MetaM α := do
  let found ← try some <$> (whole target (hooks, starts)) state catch x => do
    if (← state.get).asked.isNone || fuel == 0 then throw x
    pure none
  if let some (v, p) := found then return ← k ran v p
  let some (prog, act) := (← state.get).asked | throwError "a run"
  state.modify fun s => { s with asked := none }
  let (``Act.call, #[i, _]) := act.getAppFnArgs | throwError "the start of the model"
  let .lit (.natVal init) ← Family.head i | throwError "the start of the model"
  let type := mkConst ``V
  withLocalDeclD `v type fun v => withLocalDeclD `vs (mkApp (mkConst ``List [0]) type) fun vs => do
    let states ← mkAppM ``List.cons #[v, vs]
    let result := mkApp2 (mkConst ``Run.done) states (mkConst ``Bool.false)
    let args := #[prog, mkConst ``budget, toExpr ([] : List V), act]
    -- A range that is folded has the comparison in it, and the hypothesis is about the program with the real one.
    let runs ← mkLambdaFVars #[hooks.cmp] (mkAppN (mkConst ``run) args)
    withLocalDeclD `start (← mkEq (runs.beta #[mkConst ``icmp]) result) fun start => do
      let copy ← mkEqTrans (← mkCongrFun hooks.runIs hooks.cmp) (← mkCongrArg (mkConst ``Cmp.run) hooks.cmpIs)
      let same ← args.foldlM mkCongrFun (← mkEqTrans copy (← mkEqSymm (mkConst ``run_same)))
      let real ← mkExpectedTypeHint (← mkCongrArg runs hooks.cmpIs) (← mkEq (runs.beta #[hooks.cmp]) (runs.beta #[mkConst ``icmp]))
      underStarts hooks target state (starts ++ [{ prog, act, result, proof := ← mkEqTrans same (← mkEqTrans real start) }])
        (ran ++ [Ran.mk prog init states start]) (fuel - 1) k

private def numeral (z : Int) : Lean.Expr := toExpr z

/-- See the head of this file. -/
elab "count_read " p:ident path:str model:str const:str low:num high:num : command => liftTermElabM do
  let (m, x, ns) := (model.getString, const.getString, p.getId)
  let (lo, hi) := (Int.ofNat low.getNat, Int.ofNat high.getNat)
  unless lo ≤ hi do throwError "{x} has no value from {lo} to {hi}"
  let g ← graphAt path.getString
  let some o := ownerOf g m x | throwError "model {m} gives {x} no value, or its name is in two files"
  let [own] := values g o x | throwError "model {o} gives {x} more than one value"
  let .mk (.int own') span := own | throwError "model {o} gives {x} a value that is no number"
  let c := fun (x : Name) => mkConst (ns ++ x)
  let (graph, owner) := (c `graph, c `owner)
  declare (ns ++ `graph) (mkConst ``Graph) (toExpr g) false
  declare (ns ++ `owner) (mkConst ``String) (toExpr o) false
  let (mE, xE, loE, hiE) := (toExpr m, toExpr x, numeral lo, numeral hi)
  let owned ← mkEq (← mkAppM ``ownerOf #[graph, mE, xE]) (← mkAppM ``Option.some #[owner])
  declare (ns ++ `owned) owned (← evaluated owned) true
  let once ← mkEq (← mkAppM ``values #[graph, owner, xE]) (← mkListLit (mkConst ``Surface.Expr) [toExpr own])
  declare (ns ++ `once) once (← evaluated once) true
  let graphAt' (n : Lean.Expr) := mkAppN (mkConst ``withNumber) #[graph, owner, xE, n]
  -- The reader, with the number as a variable.
  let int := mkConst ``Int
  let le (a b : Lean.Expr) := mkAppM ``LE.le #[a, b]
  let (init, context, reads) ← withLocalDeclD `n int fun n => do
    withLocalDeclD `low (← le loE n) fun low => do withLocalDeclD `high (← le n hiE) fun high => do
    let (cmp, dom, run) := (mkConst ``icmp, mkConst ``Cmp.domainOf, mkConst ``Cmp.run)
    withLocalDeclD `cmp (← inferType cmp) fun c => do withLocalDeclD `cmpIs (← mkEq c cmp) fun cIs => do
    withLocalDeclD `dom (← inferType dom) fun d => do withLocalDeclD `domIs (← mkEq d dom) fun dIs => do
    withLocalDeclD `run (← inferType run) fun r => do withLocalDeclD `runIs (← mkEq r run) fun rIs => do
      let hooks : Hooks := { number := n, cmp := c, cmpIs := cIs, dom := d, domIs := dIs, run := r, runIs := rIs }
      let g' := graphAt' n
      let target := mkAppN (mkConst ``Go.F0.V11.Dom.readS) #[r, d, c, g', mE]
      underStarts hooks target (← IO.mkRef {}) [] [] 2 fun ran v p => do
        let some p := p | throwError "a reader that asks nothing about {x}"
        unless v.isAppOf ``Except.ok do throwError "the reader refuses the model"
        let context := v.appArg!.replace fun e => if e.isAppOf ``Cmp.compact then some (toExpr ([] : List V)) else none
        -- A range that is folded has the comparison in it.
        let context ← mkLambdaFVars #[n] (context.replaceFVar c cmp)
        if context.hasFVar then throwError "a program that depends on more than {x}"
        let some first := ran.head? | throwError "a model without a start"
        unless ran.all (·.init == first.init) do throwError "two starts"
        let proof ← mkLambdaFVars #[c, cIs, d, dIs, r, rIs] p
        let proof := mkAppN proof #[cmp, ← mkEqRefl cmp, dom, ← mkEqRefl dom, run, ← mkEqRefl run]
        let proof ← mkEqTrans (mkApp2 (mkConst ``read_same) g' mE) proof
        let one (r : Ran) (rest : Array Lean.Expr → MetaM Lean.Expr) := rest #[r.states.appFn!.appArg!, r.states.appArg!, r.start]
        let proof ← match ran with
          | [a, b] => one a fun xs => one b fun ys => mkLambdaFVars (#[n, low, high] ++ xs ++ ys) proof
          | [a] => do
            let (v, vs) := (a.states.appFn!.appArg!, a.states.appArg!)
            withLocalDeclD `w (mkConst ``V) fun w => do withLocalDeclD `ws (← inferType vs) fun ws => do
            let states ← mkAppM ``List.cons #[w, ws]
            let S := (context.beta #[n])
            let program ← mkAppM ``Context.base #[← mkAppM ``StepContext.context #[S]]
            withLocalDeclD `again (mkApp3 (mkConst ``Starts) program (mkRawNatLit a.init) states) fun again => do
              let rule := mkAppN (mkConst ``one_start) #[program, mkRawNatLit a.init, a.states, states,
                mkApp2 (mkConst ``readS) g' mE, S, a.start, again, proof]
              mkLambdaFVars #[n, low, high, v, vs, a.start, w, ws, again] rule
          | _ => throwError "more than two runs of the start"
        pure (first.init, context, proof)
  declare (ns ++ `context) (← mkArrow int (mkConst ``StepContext)) context false
  declare (ns ++ `start) (mkConst ``Nat) (mkRawNatLit init) false
  let readsAs := mkAppN (mkConst ``ReadsAs) #[graph, mE, owner, xE, loE, hiE, c `context, c `start]
  declare (ns ++ `reads) readsAs reads true
  -- What the claim says of the source beside the outcome.
  let (plan, filters) ← match prepare g m with
    | .ok r => pure r
    | .error e => throwError "admission: {e}"
  let listed ← match listing plan m with
    | .ok l => pure l
    | .error e => throwError "step properties: {e}"
  let scope := scopeOfList (uncovered plan)
  let settings := toExpr (SourceStatementV11.slots filters)
  let (properties, coverage) := (toExpr listed, toExpr (coverageOf plan))
  let pending ← mkAppM ``SourceStatementV11.pendingOf #[graph, mE]
  let described := mkAppN (mkConst ``DescribedAs) #[graph, mE, owner, xE, scope, settings, properties, pending, coverage]
  let proof ← withLocalDeclD `n int fun n => do
    let g' := graphAt' n
    let a ← evaluated (← mkEq (mkAppN (mkConst ``describes) #[g', mE, scope, settings, properties, coverage]) (mkConst ``Bool.true))
    let b ← evaluated (← mkEq (← mkAppM ``SourceStatementV11.pendingOf #[g', mE]) pending)
    mkLambdaFVars #[n] (← mkAppM ``And.intro #[a, b])
  declare (ns ++ `described) described proof true
  -- The claim, if the programs are safe.
  let deadlock ← Family.head (mkApp (mkConst ``Program.deadlock) (mkApp (mkConst ``Context.base)
    (mkApp (mkConst ``StepContext.context) (mkApp (c `context) (numeral own')))))
  let field (f : Lean.Expr → Lean.Expr) (v : Lean.Expr) : MetaM Lean.Expr := withLocalDeclD `n int fun n => do
    mkLambdaFVars #[n] (← evaluated (← mkEq (f (mkApp (mkConst ``Context.base) (mkApp (mkConst ``StepContext.context)
      (mkApp (c `context) n)))) v))
  let safe ← withLocalDeclD `n int fun n => do
    mkForallFVars #[n] (← mkArrow (← le loE n) (← mkArrow (← le n hiE) (mkApp3 (mkConst ``SafeFor) (c `context) (c `start) n)))
  let claim := mkAppN (mkConst ``CountClaim) #[graph, mE, owner, xE, loE, hiE, scope, settings, properties, pending, deadlock]
  let rule ← withLocalDeclD `safe safe fun safe => do
    let known := #[← mkDecideProof (← le (numeral 0) loE), ← mkDecideProof (← le loE hiE), c `owned, c `once, c `reads, c `described,
      ← field (mkApp (mkConst ``Program.scope)) coverage, ← field (mkApp (mkConst ``Program.deadlock)) deadlock, safe]
    let implicit := #[graph, mE, owner, xE, loE, hiE, c `context, c `start, scope, settings, properties, pending, coverage, deadlock,
      toExpr own]
    mkLambdaFVars #[safe] (mkAppN (mkConst ``count_claim) (implicit ++ known))
  declare (ns ++ `claimed) (← mkArrow safe claim) rule true
  -- Today's reader, at the number of the source. With a range up to the number that takes a list of its starts, however many they are,
  -- so it is left out there: `CountStatementV11.at_source` says the same of the claim.
  let listed := (context.find? (·.isConstOf ``Cmp.mkOp)).isNone
  if listed && lo ≤ own' && own' ≤ hi then
    let at_ := mkApp (c `context) (numeral own')
    let runs (program : Lean.Expr) : MetaM (Lean.Expr × Lean.Expr × Lean.Expr) := do
      let ran ← Family.head (mkAppN (mkConst ``run) #[mkApp (mkConst ``Program.prog) program, mkConst ``budget, toExpr ([] : List V),
        mkApp2 (mkConst ``Act.call) (c `start) (toExpr ([] : List Core))])
      let (``Run.done, #[states, _]) := ran.getAppFnArgs | throwError "the model does not start"
      let states ← Family.head states
      let (``List.cons, #[_, v, vs]) := states.getAppFnArgs | throwError "the model has no start"
      let proof ← mkExpectedTypeHint (← mkEqRefl ran) (mkApp3 (mkConst ``Starts) program (c `start) states)
      pure (v, vs, proof)
    let (v, vs, a) ← runs (mkApp (mkConst ``Context.base) (mkApp (mkConst ``StepContext.context) at_))
    let (w, ws, b) ← runs (mkApp (mkConst ``StepContext.table) at_)
    let today := mkAppN (mkConst ``today_of) #[graph, mE, owner, xE, loE, hiE, c `context, c `start, numeral own', toExpr span, v, vs, w, ws,
      c `once, ← mkDecideProof (← le loE (numeral own')), ← mkDecideProof (← le (numeral own') hiE), c `reads, a, b]
    declare (ns ++ `today) (← inferType today) today true
  let source := if lo ≤ own' && own' ≤ hi then m!"with {own'} in the source" else m!"and the source has {own'}"
  logInfo m!"{x}={lo}..{hi} {source}, {if deadlock.isConstOf ``Bool.true then "deadlock included" else "deadlock is not checked"}"

end F0.V11.Count
