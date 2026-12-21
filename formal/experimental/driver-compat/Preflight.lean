import Selection

namespace Pillar
open Lean (Json)

/-- The parent supplies its retained graph, selection and executed program.
    Neither candidate bytes nor a proposed issuer participate. -/
def preflight (raw : Json) : Except String Issuer := do
  let graph ← Surface.decodeGraph (← raw.getObjVal? "graph")
  let model ← raw.getObjValAs? String "model"
  let program ← SpockIR.decodeProgram (← raw.getObjVal? "program")
  unless CertifiedRun.continuationFree program do throw "nested action continuation (#608)"
  unless model == program.model.name && !program.model.deadlock do throw "policy mismatch"
  return (← select graph model).val

run_cmd do
  let decision ← IO.ofExcept (preflight (← readInput))
  IO.FS.writeFile "proposal.json" (Json.str decision.tag).compress

end Pillar
