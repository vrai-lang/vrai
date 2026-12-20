import PortablePublish

namespace GraphControls
open Lean Portable

elab "changedGraph%" : term => do
  let (g, model) ← F0029.Induction.input
  return toExpr ({g with entry := "other.spock"}, model)

elab "changedModel%" : term => do
  let (g, _) ← F0029.Induction.input
  return toExpr (g, "other")

def wrongGraph : Surface.Graph × String := changedGraph%
def wrongModel : Surface.Graph × String := changedModel%

private def reject (env : Environment) (decl : Name) (expected : String) : IO Unit := do
  try
    checkGraph publish env decl
  catch e =>
    unless e.toString == expected do throw e
    return
  throw (IO.userError s!"unexpected graph acceptance for {decl}")

#eval show CoreM Unit from do
  let env ← getEnv
  let raw := ``F0029.Induction.Run.raw
  checkGraph publish env raw
  for name in [``wrongGraph, ``wrongModel] do
    reject env name "compiled graph or selection disagrees with reviewed export"
    IO.println s!"rejected {name}"
  for (path, reason) in [("source.spock", "unreviewed source"),
      ("report.json", "wrong portable claim or seal"),
      ("surface.json", "staged family inputs changed"),
      ("family", "staged family inputs changed"), ("selection", "staged family inputs changed"),
      ("claim.json", "reconstructed family subject disagrees with verifier")] do
    let original ← IO.FS.readBinFile path
    try
      IO.FS.writeBinFile path (original.push 10)
      reject env raw reason
      IO.println s!"rejected changed {path}"
    finally
      IO.FS.writeBinFile path original
  checkGraph publish env raw

end GraphControls
