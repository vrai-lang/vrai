import FamilyAcceptedFull

/- Installation only. Record the transitive imports of the selected
   production proof before admitting its objects to the CLI seal. -/
open F0029.Induction.Run

example : Pipeline.Surface.Tr.accept request.1 request.2 =
    .ok (familyFull header.labels.length) := acceptedAnchor

run_cmd F0029.Induction.audit ``acceptedAnchor
run_cmd do
  let env ← Lean.getEnv
  let mut rows : Array (String × Array String) := #[]
  for name in env.header.moduleNames, data in env.header.moduleData do
    rows := rows.push (name.toString, data.imports.map fun i => i.module.toString)
  IO.FS.writeFile "bundle-imports.json" (Lean.toJson rows).compress
