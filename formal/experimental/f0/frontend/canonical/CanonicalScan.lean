import Canonical
import Surface.Json

open Surface SourceSem F0.Canonical

#eval show IO Unit from do
  for line in (← IO.FS.lines "graphs") do
    let .ok g := Lean.Json.parse line >>= decodeGraph | throw (IO.userError "decode")
    for m in g.models do
      let .ok (_, .ready _ xs) := F0.Loading.read g m | continue
      let why := match read g m with
        | .ok c => if xs = c.starts then "ready" else "drift"
        | .error (.admission s) => s
        | .error (.gap (.frame s)) => s
        | .error _ => "gap"
      IO.println s!"ROW\t{g.entry}\t{m}\t{why}"
