import Preflight
import Boundary

/- Host transport only. The pure selector receives the serialized retained
   value without access to the original files, snapshot or executed IR. -/
run_cmd do
  let decision ← IO.ofExcept (Pillar.preflight (← Pillar.readInput))
  IO.FS.writeFile "proposal.json" decision.compress
