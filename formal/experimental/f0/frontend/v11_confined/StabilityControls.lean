import V11ConfinedSearch

open F0.V11

/-- A shortcut is a valid continuation, but its length alone cannot
rule out a fair run on another branch. -/
def main (args : List String) : IO Unit := do
  let [file] := args | throw (.userError "expected a graph")
  let g ← graphFile file
  let v := fun n => V.con 0 [.int n]
  let evidence := fun n => KeptQ.mk (treeOf [
    (v 0, .step n (v 3)), (v 1, .step 2 (v 2)), (v 2, .step 1 (v 3)), (v 3, .loop ⟨[], v 3, []⟩)]) []
  for model in ["settles", "filtered", "cycle", "intermittent", "missing", "blocked"] do
    let .ok c := readQ g model | throw (.userError model)
    let [j] := c.judged | throw (.userError model)
    let .closed states := Search.exploreR c.refined 10 | throw (.userError model)
    let all := build states
    let positive := model == "settles" || model == "filtered"
    if positive && !closesQ c all (evidence 1).ways then throw (.userError "invalid shortcut")
    if provesQ c j.at_ all (evidence 1) then throw (.userError s!"{model}: accepted shortcut rank")
    unless provesQ c j.at_ all (evidence 3) == positive do throw (.userError s!"{model}: wrong stability verdict")
    let proposed := (Search.descendingWaysQ c states).any fun rows =>
      let ways := treeOf rows
      Search.stabilityQ c states j ways && provesQ c j.at_ all ⟨ways, []⟩
    unless proposed == positive do throw (.userError s!"{model}: wrong proposal")
    IO.println s!"{model}: checked"
