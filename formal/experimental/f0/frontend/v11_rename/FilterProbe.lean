import RenameFiltered

open F0.V11

def main (args : List String) : IO UInt32 := do
  let [path, model] := args | throw (.userError "expected graph and model")
  let g ← graphFile path
  match Rename.readFiltered g model with
  | .error e => IO.println s!"refused {e}"
  | .ok (c, fs) =>
    for a in fs do
      IO.println s!"{a.1.type} {a.2.1} program {(Rename.checkOne c.base a).isSome} with filters {(Rename.ruleFor c a).isSome}"
    if (Rename.checkFiltered g model (fs.map Prod.fst)).isSome then IO.println "candidate"
    else IO.println "refused no derivation"
  return 0
