import Report
import V11Load
import SymEdge
import SymRefine
import RankSym
import ContinuationSym

/-! Literals for a symbolic proof. None of them runs `init`, which may have too many results to
list. The kernel checks each against its own reading of the graph (`AroundC`). -/
namespace Report
open Lean Elab Term

private def name : TermElabM (TSyntax `str) := return Syntax.mkStrLit (← model)

/-- The program and its constraints, without starts. -/
elab "stubOf%" : term => do elabTerm (← `(contextStub% "graph.json" $(← name):str)) none
/-- The place of `init` among the actions. -/
elab "initOf%" : term => do elabTerm (← `(initPlace% "graph.json" $(← name):str)) none
/-- The first choice for checking a fault or violation at a start in pieces. -/
elab "firstChoice%" : term => do elabTerm (← `(choice% "graph.json" $(← name):str)) none
/-- The constraints as the source names them. -/
elab "askedOf%" : term => do elabTerm (← `(asked% "graph.json" $(← name):str)) none
/-- The step properties and the table that they run on, without its starts. -/
elab "judgedOf%" : term => do elabTerm (← `(judged% "graph.json" $(← name):str)) none
/-- One request that the claim covers, by its place among them, with the table that it runs on. -/
elab "refinedOf% " i:num : term => do elabTerm (← `(refined% "graph.json" $(← name):str $i:num)) none

/-- What the source says of its rankings, and the one that the claim is about. -/
private def ranked : Elab.Term.TermElabM (F0.V11.Rankings × F0.V11.Ranked) := do
  let some r ← ranking | throwError "no ranking"
  readable "ranking" (F0.V11.rankedOf (← source) (← model) r.source.index)
elab "rankings%" : term => return toExpr (← ranked).1
elab "rankSource%" : term => return toExpr (← ranked).2.source
elab "rankedOf%" : term => return toExpr (← ranked).2
elab "rankPlace%" : term => return toExpr (← ranked).2.source.index

elab "standaloneFairness%" : term => do
  let some (_, f) ← symbolicFairness (← claimed) | throwError "no standalone fairness"
  return toExpr f

end Report
