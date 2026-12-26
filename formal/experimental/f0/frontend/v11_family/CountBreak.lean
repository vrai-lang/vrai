import CountRead

/-!
# A failure of the source as it is

`count_breaks p "graph.json" "model" "X" lo hi` comes after `count_read` with the same arguments. A breadth first search from the starts
at the number of the source proposes a trace to a state that fails, or to a step that breaks a step property. The kernel replays it.
It declares `p.broken`, today's `StepStatementV11.Claim` with that failure, and `p.refuted`: no `CountClaim` about this domain holds, however
the source is described.
-/

namespace F0.V11.Count
open Surface NumberStatementV11 CountStatementV11 StepStatementV11

/-- A failure that the search proposes, with the trace to it, last state first. Nothing trusts it. -/
inductive Failing where
  | state (trace : List V) (failure : SourceSem.Failure)
  | step (trace : List V) (failure : StepFailure)

partial def failing (s : StepContext) (limit : Nat) : Option Failing := go [] (s.context.base.starts.map ([·])) []
where
  /-- `next` has the traces of the next layer. -/
  go (seen : List V) : List (List V) → List (List V) → Option Failing
    | [], [] => none
    | [], next => go seen next.reverse []
    | [] :: rest, next => go seen rest next
    | tr@(v :: _) :: rest, next =>
      if seen.length > limit then none else
      if seen.any (·.same v) then go seen rest next else
      match s.context.base.diagnostic v with
      | .ok (some f) => some (.state tr f)
      | .ok none =>
        let edges := s.context.base.edges v
        match edges.findSome? fun w => match s.judge ⟨v, w⟩ with | .ok (some f) => some (w, f) | _ => none with
        | some (w, f) => some (.step (w :: tr) f)
        | none => go (v :: seen) rest ((edges.map (· :: tr)).reverse ++ next)
      | _ => none

theorem state_fails {g m scope s tr f} (today : readS g m = .ok s) (covers : s.context.base.scope = scope)
    (replay : brokenC s.context tr f = true) : ViolationC g m scope tr f :=
  violationC (boundC_of_boundS ⟨today, covers⟩) replay

theorem step_fails {g m scope s tr f} (today : readS g m = .ok s) (covers : s.context.base.scope = scope)
    (replay : brokenS s tr f = true) : ViolationS g m scope tr f := violationS ⟨today, covers⟩ replay

open Lean Meta Elab Command
open Family (declare evaluated graphAt scopeOfList)

/-- See the head of this file. -/
elab "count_breaks " p:ident path:str model:str const:str low:num high:num : command => liftTermElabM do
  let (m, x, ns) := (model.getString, const.getString, p.getId)
  let g ← graphAt path.getString
  let some o := ownerOf g m x | throwError "no {x}"
  let [.mk (.int n) _] := values g o x | throwError "no number"
  let s ← match readS g m with
    | .ok s => pure s
    | .error _ => throwError "the reader refuses the model"
  let some found := failing s 10000 | throwError "no failure at {x}={n}"
  let (graph, mE) := (mkConst (ns ++ `graph), toExpr m)
  let today := mkConst (ns ++ `today)
  let some (_, _, read) := (← inferType today).eq? | throwError "today"
  let context := read.appArg!
  let states := mkApp (mkConst ``StepContext.context) context
  let (plan, filters) ← match prepare g m with
    | .ok r => pure r
    | .error e => throwError "admission: {e}"
  let listed ← match listing plan m with
    | .ok l => pure l
    | .error e => throwError "step properties: {e}"
  let coverage := toExpr (coverageOf plan)
  let covers ← evaluated (← mkEq (mkApp (mkConst ``Program.scope) (mkApp (mkConst ``Context.base) states)) coverage)
  let yes := mkConst ``Bool.true
  let (outcome, violation) ← match found with
    | .state tr f => do
      let replay ← evaluated (← mkEq (mkApp3 (mkConst ``brokenC) states (toExpr tr) (toExpr f)) yes)
      pure (mkApp2 (mkConst ``Outcome.violation) (toExpr tr) (toExpr f), ← mkAppM ``state_fails #[today, covers, replay])
    | .step tr f => do
      let replay ← evaluated (← mkEq (mkApp3 (mkConst ``brokenS) context (toExpr tr) (toExpr f)) yes)
      pure (mkApp2 (mkConst ``Outcome.stepViolation) (toExpr tr) (toExpr f), ← mkAppM ``step_fails #[today, covers, replay])
  let (scope, slots, properties) := (scopeOfList (uncovered plan), toExpr (SourceStatementV11.slots filters), toExpr listed)
  let described ← evaluated (← mkEq (mkAppN (mkConst ``describes) #[graph, mE, scope, slots, properties, coverage]) yes)
  let claim := mkAppN (mkConst ``StepStatementV11.claim) #[graph, mE, scope, slots, properties, coverage, outcome, described, violation]
  declare (ns ++ `broken) (← inferType claim) claim true
  let z (k : Int) : Lean.Expr := toExpr k
  let (lo, hi) := (z (Int.ofNat low.getNat), z (Int.ofNat high.getNat))
  unless Int.ofNat low.getNat ≤ n && n ≤ Int.ofNat high.getNat do throwError "{n} is not in the domain"
  let no ← evaluated (← mkEq (mkApp (mkConst ``fails) outcome) yes)
  let proof ← mkAppM ``refuted #[mkConst (ns ++ `once), ← mkDecideProof (← mkAppM ``LE.le #[lo, z n]),
    ← mkDecideProof (← mkAppM ``LE.le #[z n, hi]), mkConst (ns ++ `broken), no]
  declare (ns ++ `refuted) (← inferType proof) proof true

end F0.V11.Count
