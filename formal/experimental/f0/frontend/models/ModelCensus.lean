import ModelCompose
import Surface.Json

open Surface SourceSem F0.Models

private def outcome : Loaded → String
  | .ready .. => "ready"
  | .gap (.frame s) => "frame " ++ s
  | .gap (.construct s _) => "construct " ++ s
  | .gap (.name n) => "name " ++ n
  | .gap .fuel => "fuel"
  | .stop _ => "stop"

-- Diagnostics only. No admission or proof claim follows from this scan.
#eval show IO Unit from do
  for line in (← IO.FS.lines "graphs") do
    let .ok g := Lean.Json.parse line >>= decodeGraph | throw (IO.userError "decode")
    for m in g.models do
      let before := outcome (load g m)
      match compose g m with
      | .error e => IO.println s!"ROW\t{g.entry}\t{m}\t{before}\t{repr e}\t-\t-\t-"
      | .ok c =>
        let full := outcome (load c.flatten m)
        let result := outcome (load c.frameGraph m)
        let pending := c.pending.filterMap fun s =>
          match s.entry with | .set k .. => some k.text | _ => none
        let count := match resolve g m with
          | .ok r => toString r.ctx.frame.requests.length
          | .error _ => "-"
        IO.println s!"ROW\t{g.entry}\t{m}\t{before}\t{full}\t{result}\t{count}\t{String.intercalate "," pending}"
