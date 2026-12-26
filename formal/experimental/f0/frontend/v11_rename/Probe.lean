import RenameQuote

open F0.V11

/-- Diagnostic only. The driver requires a separate kernel check of the result. -/
def main (args : List String) : IO UInt32 := do
  let [path, model] := args | throw (.userError "expected graph and model")
  let g ← graphFile path
  match Rename.read g model with
  | .error e => IO.println s!"refused {e}"
  | .ok (q, fs) =>
    for a in fs do
      let ok := (Rename.checkOne q a).isSome
      IO.println s!"{a.1.type} {a.2.1} {ok}"
    if (Rename.check g model (fs.map Prod.fst)).isSome then IO.println "candidate"
    else IO.println "refused no derivation"
  return 0
