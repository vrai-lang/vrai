import BoundSearch
open Surface SourceSem F0.Canonical Frontend.BoundFinite
#eval show IO Unit from do
  for line in (← IO.FS.lines "graphs") do
    let .ok g := Lean.Json.parse line >>= decodeGraph | throw (IO.userError "decode")
    for m in g.models do
      let why := match read g m with
        | .ok c =>
          let gaps := c.starts.filterMap fun v => match c.diagnostic v with
            | .gap g => some (describe g)
            | _ => none
          s!"{gaps.length}/{c.starts.length} {gaps.headD "-"}"
        | .error (.admission s) => s
        | .error (.gap g) => describe g
        | .error _ => "stop"
      IO.println s!"ROW\t{g.entry}\t{m}\t{why}"
