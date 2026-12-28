import V11Witness

/-! Decode the engine's suggested trace outside the proof's import closure.
The audit re-encodes the literal states that the kernel checked. -/
open F0.V11

run_cmd do
  let g ← graphFile "graph.json"
  let m ← IO.FS.readFile "model"
  let tr ← engineTrace g m "engine.json"
  IO.FS.writeFile "excluded.json" (Certificate.toJson ⟨m, none, tr⟩).compress
