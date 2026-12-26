import ProposeRankedMap

/-! Untrusted strategy choice from the effective source settings. No state
enumeration here. Each route must load and prove its own statement. -/
open F0.V11

def main (args : List String) : IO Unit := do
  let [m] := args | throw (.userError "expected a model")
  let g ← graphFile "graph.json"
  let .ok (plan, filters) := prepare g m | throw (.userError "no plan")
  let write := IO.FS.writeFile "route"
  if filters.isEmpty then return ← write "finite"
  let some c := Sym.RankedMap.candidate g m | throw (.userError "no constrained fair reading")
  let weak := c.judged.all fun f => f.goals.fairness.clauses.all fun k => !k.strong
  if weak then
    if let .ok k := Sym.Make.firstRanking plan m then
      if (rankedOf g m k).isOk then return ← write "ranked"
  write "within"
