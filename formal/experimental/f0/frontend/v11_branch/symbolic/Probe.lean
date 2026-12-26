import FairReachSearch

open F0.V11 FairReach Search.FairReach

def main (args : List String) : IO Unit := do
  let [file, model] := args | throw (.userError "expected graph and model")
  let some q := readQuestion (← graphFile file) model | return ← IO.println "unsupported"
  let some e := propose q | return ← IO.println "open"
  IO.println s!"{q.place.position} {q.place.index} {!e.negative}"
