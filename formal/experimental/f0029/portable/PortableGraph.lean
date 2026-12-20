import PortableInput
import DriverUniversal

namespace Portable
open Lean

-- Independently reconstruct the quoted expression from the reviewed bytes
-- in the report. Neither the staged JSON nor the selector supplies the
-- expected value. The Surface decoder and quotation remain trusted.
def checkGraph (p : Policy) (env : Environment) (decl : Name) : IO Unit := do
  let bytes ← reviewedSurface p
  let some text := String.fromUTF8? bytes | throw (IO.userError "invalid Surface encoding")
  let graph ← IO.ofExcept (Surface.decodeGraph (← IO.ofExcept (Json.parse text)))
  let some (.defnInfo d) := env.find? decl | throw (IO.userError "missing graph declaration")
  unless (⟨d.value⟩ : ExprStructEq) == ⟨toExpr (graph, p.model)⟩ do
    throw (IO.userError "compiled graph or selection disagrees with reviewed export")
  unless (← IO.FS.readBinFile "surface.json") == bytes &&
      (← IO.FS.readFile "selection") == p.model && (← IO.FS.readFile "family") == p.carrier do
    throw (IO.userError "staged family inputs changed")
  unless (← IO.FS.readFile "claim.json") == p.subject.compress do
    throw (IO.userError "reconstructed family subject disagrees with verifier")

end Portable
