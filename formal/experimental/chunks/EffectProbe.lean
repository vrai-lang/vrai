import EffectInputs

/- Executable sizing only. No closure proof imports the probe. -/
namespace SourceSem.Chunks.Effects
open Fixtures

def inspect (g : Surface.Graph) : String := Id.run do
  let .ready ctx starts := load g "m" | return "load refused"
  let rows := reach g "m" 1024
  let mut raw := 0
  let mut checked := 0
  for v in rows do
    let .done ws false := step ctx v | return "step gap or fault"
    raw := raw + ws.length
    if generated ctx.frame v = .ok (some (.verdict .holds)) then checked := checked + 1
  let some (count, crossing) := edges g "m" rows | return "missing successor"
  return s!"{g.entry}: {starts.length} starts, {rows.length} rows, {raw} candidates, " ++
    s!"{count} edges, {crossing} crossing { (plan g "m" rows 112).size } blocks, " ++
    s!"{checked} generated checks hold, checkSafe={checkSafe g "m" rows}"

#eval inspect twoCounters
#eval inspect initOrder
end SourceSem.Chunks.Effects
