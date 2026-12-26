import FamilyRead
import V11ConstrainCert
import V11Search

/-!
# A failing trace of the source as it is

`family_breaks p "graph.json" "model"` comes after `family_read`. The search of `V11Search` proposes a trace at the size of the
source, and the kernel replays it. It declares `p.broken`, today's `Claim` with that violation. So a family claim about
this source is false.
-/

namespace F0.V11.Family
open Surface SourceStatementV11
open Lean Meta Elab Command

elab "family_breaks " p:ident path:str model:str : command => liftTermElabM do
  let (m, ns) := (model.getString, p.getId)
  let g ← graphAt path.getString
  let c ← match readC g m with
    | .ok c => pure c
    | .error e => throwError Search.describe e
  let (trace, failure) ← match Search.explore c 100000 with
    | .failed trace failure _ => pure (trace, failure)
    | _ => throwError "no failing trace with the atoms of the source"
  let today := mkConst (ns ++ `today)
  let some (_, _, read) := (← inferType today).eq? | throwError "today"
  let context := read.appArg!
  let (graph, mE, tr, f) := (mkConst (ns ++ `graph), toExpr m, toExpr trace, toExpr failure)
  let plan ← match prepare g m with
    | .ok (plan, _) => pure plan
    | .error e => throwError e
  let coverage := toExpr (coverageOf plan)
  let covers ← evaluated (← mkEq (← mkAppM ``Program.scope #[← mkAppM ``Context.base #[context]]) coverage)
  let bound := mkAppN (mkConst ``And.intro) #[← inferType today, ← inferType covers, today, covers]
  let replay ← evaluated (← mkEq (mkAppN (mkConst ``brokenC) #[context, tr, f]) (mkConst ``Bool.true))
  let violation := mkAppN (mkConst ``violationC) #[graph, mE, coverage, context, tr, f, bound, replay]
  let (scope, slots) := (scopeOfList (SourceDraft.omitted plan), toExpr (c.constraints.map (·.source.setting)))
  let described ← evaluated (← mkEq (mkAppN (mkConst ``describes) #[graph, mE, scope, slots, coverage]) (mkConst ``Bool.true))
  let outcome := mkApp2 (mkConst ``Outcome.violation) tr f
  let claim := mkAppN (mkConst ``SourceStatementV11.claim) #[graph, mE, scope, slots, coverage, outcome, described, violation]
  declare (ns ++ `broken) (← inferType claim) claim true

end F0.V11.Family
