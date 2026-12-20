import Pipeline.Surface.Cli
import Pipeline.Surface.Tr.Accept
import Surface.Json

/-! Observational differential only, outside any certificate.

For each `KEY<TAB>GRAPH<TAB>MODEL` line of `batch.tsv` in the working directory, print the
line `pipeline verdict GRAPH MODEL` prints, prefixed by `DIFFERENTIAL KEY`. The front end is
the typed translator's: `Tr.Frontend.tr` defines `meaning` as below, and `verdictLine` reads
nothing else from it. -/
namespace Differential
open Lean

def frontend (g : _root_.Surface.Graph) : Pipeline.Surface.Frontend :=
  { Pipeline.Surface.Frontend.failing "differential: only meaning is read" with
    meaning := fun m => (·.meaning) <$> Pipeline.Surface.Tr.accept g m }

#eval show IO Unit from do
  for line in (← IO.FS.readFile "batch.tsv").splitOn "\n" do
    let [key, path, model] := line.splitOn "\t" | continue
    let row := match Json.parse (← IO.FS.readFile path) >>= _root_.Surface.decodeGraph with
      | .ok g => Pipeline.Surface.verdictLine (frontend g) model
      | .error e => Json.mkObj [("model", Json.str model), ("decode_error", Json.str e)]
    IO.println s!"DIFFERENTIAL {key} {row.compress}"

end Differential
