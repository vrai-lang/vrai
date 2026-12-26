import ImportProposal
import CanonicalQuote

/-! Untrusted routing only. No branch here issues a verdict. Do not select
a single-property proof for a model containing other, unread questions. -/
open F0.V11

def route (g : Surface.Graph) (m : String) : String := Id.run do
  if (FairReach.readQuestion g m).isSome then return "fair"
  let .ok c := readW g m | return "unsupported"
  if c.judged.isEmpty || c.judged.length != c.older.older.standings.length then
    return "unsupported"
  if (BranchRegion.decideSource g m).isSome then return "progress"
  if (LocalChoices.checkSource g m).isSome then return "choices"
  if (Exclusion.results g m).isSome then return "exclusion"
  if (Boundary.checkSource g m).isSome then return "boundary"
  if (Orders.checkSource g m).isSome then return "orders"
  return "open"

def main (args : List String) : IO Unit := do
  let [file, model] := args | throw (.userError "expected graph and model")
  let g ← graphFile file
  let first := route g model
  if first != "unsupported" then return ← IO.println first
  let .ok flat := BranchImports.lower g model | return ← IO.println "unsupported"
  let choice := route flat model
  if choice == "unsupported" then return ← IO.println choice
  let some answers := Search.ImportProposal.propose flat model choice | return ← IO.println "open"
  IO.println s!"linked {choice}"
  for (k, b) in answers do IO.println s!"{k.position} {k.index} {b}"
