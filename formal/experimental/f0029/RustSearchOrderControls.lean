import CertifiedRun.Driver

/- Direct calls to the legacy checker must not enable a different issuer.
   The cases come from real VM executions, including both B0 verdicts. -/
open Lean
run_cmd do
  let raw ← IO.FS.readFile "orders.json"
  let rows ← IO.ofExcept (Json.parse raw >>= Json.getArr?)
  unless rows.size == 10 do throwError "incomplete corpus of executed programs"
  for row in rows do
    let program ← IO.ofExcept <| SpockIR.decodeProgram (← IO.ofExcept (row.getObjVal? "program"))
    let expected ← IO.ofExcept <| row.getObjValAs? Bool "eligible"
    unless CertifiedRun.continuationFree program == expected do
      throwError "wrong order decision on {program.model.name}"
    IO.println s!"{program.model.name}: continuationFree = {expected}"
  for file in ["one_proc.json", "two_procs.json", "one_proc-forged.json", "two_procs-forged.json"] do
    let result ← CertifiedRun.check (← IO.FS.readFile file)
    match result with
    | .error "unsupported: nested action continuation (#608)" =>
      IO.println s!"{file}: standalone checker refused"
    | .error err => throwError "wrong refusal {err}"
    | .ok () => throwError "standalone checker accepted nested action continuation"
