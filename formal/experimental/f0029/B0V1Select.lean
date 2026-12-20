import B0V1Packet
import RustSearchQuotation

/-! Select once from the decoded source, before any proof or recording.
    Only grammar exclusions can enter the legacy plan. -/
namespace F0029.B0.V1
open RustSearch
set_option Elab.async false

def selectContract (p : Packet) : Except String (Option RustSearch.Result) := do
  unless CertifiedRun.continuationFree p.program do
    throw "unsupported: nested action continuation (#608)"
  match classify installed p.graph p.id.model with
  | .excluded reason =>
    match reason.cause with
    | .limit .. => throw s!"B0 budget exhausted: {repr reason}"
    | _ => return none
  | .ok _ => return some (← components p).val

run_cmd do
  IO.FS.writeFile "selection-imports.json" (importGraph (← Lean.getEnv)).compress
  let raw ← IO.FS.readFile "rust-run.json"
  let p ← IO.ofExcept (Lean.Json.parse raw >>= decode)
  match ← IO.ofExcept (selectContract p) with
  | none => IO.FS.writeFile "route" "legacy"
  | some r =>
    IO.FS.writeFile "proposal.json" (response p r).compress
    IO.FS.writeFile "route" contract

end F0029.B0.V1
