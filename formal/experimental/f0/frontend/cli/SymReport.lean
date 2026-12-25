import Report
import V11Load
import SymEdge
import SymRefine
import RankSym
import ProgressBind

/-! Literals for a symbolic proof. None of them runs `init`, which may have too many results to
list. The kernel checks each against its own reading of the graph (`AroundC`). -/
namespace Report
open Lean Elab Term

private def name : TermElabM (TSyntax `str) := return Syntax.mkStrLit (← model)

/-- The program and its constraints, without starts. -/
elab "stubOf%" : term => do elabTerm (← `(contextStub% "graph.json" $(← name):str)) none
/-- The place of `init` among the actions. -/
elab "initOf%" : term => do elabTerm (← `(initPlace% "graph.json" $(← name):str)) none
/-- The constraints as the source names them. -/
elab "askedOf%" : term => do elabTerm (← `(asked% "graph.json" $(← name):str)) none
/-- The step properties and the table that they run on, without its starts. -/
elab "judgedOf%" : term => do elabTerm (← `(judged% "graph.json" $(← name):str)) none
/-- One request that the claim covers, by its place among them, with the table that it runs on. -/
elab "refinedOf% " i:num : term => do elabTerm (← `(refined% "graph.json" $(← name):str $i:num)) none

/-- What the source says of its rankings, and the one that the registry asks for. -/
private def ranked : Elab.Term.TermElabM (F0.V11.Rankings × F0.V11.Ranked) := do
  let some k := (← attempt).bind (·.ranks) | throwError "no ranking"
  readable "ranking" (F0.V11.rankedOf (← source) (← model) k)
elab "rankings%" : term => return toExpr (← ranked).1
elab "rankSource%" : term => return toExpr (← ranked).2.source
elab "rankedOf%" : term => return toExpr (← ranked).2
elab "rankPlace%" : term => return toExpr (← ranked).2.source.index

/-- The fairness of the source and its properties, each with the table that it runs on. -/
elab "fairnessOf%" : term => do elabTerm (← `(fairness% "graph.json" $(← name):str)) none
elab "propertiesOf%" : term => do elabTerm (← `(properties% "graph.json" $(← name):str)) none

end Report
