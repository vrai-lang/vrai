import Surface.Json
import Lean.Elab.Command
import B0V1Route

/- Only the frozen graph and selected model participate. No packet, result
   or proposed issuer is available to this process. -/
run_cmd do
  let raw ← IO.ofExcept (Lean.Json.parse (← IO.FS.readFile "source.json"))
  let graph ← IO.ofExcept (raw.getObjVal? "graph" >>= Surface.decodeGraph)
  let model ← IO.ofExcept (raw.getObjValAs? String "model")
  let provider ← IO.ofExcept (F0029.B0.V1.route graph model)
  IO.FS.writeFile "provider" (match provider with
    | .source => "source"
    | .recording => "recording")
