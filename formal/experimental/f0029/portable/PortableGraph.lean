import ReviewedInput
import PortableBase
import Pipeline.Surface.Verify
import Pipeline.Surface.Tr.Reading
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

namespace F0029.Induction.Run
open Pipeline.Surface Portable

set_option Elab.async false

def expectedExport : Prop := ElabSafe (Tr.Frontend.tr raw.1) raw.2

theorem portableAnchor :
    graphAt policy.anchor = raw.1 ∧ raw.2 = policy.model ∧ requestedFamily = policy.carrier := by
  have anchor : header.labels.length = policy.anchor := by kernel_rfl
  have same := original
  rw [anchor, inputExact] at same
  exact ⟨same, by kernel_rfl, by kernel_rfl⟩

run_cmd do
  checkGraph policy (← Lean.getEnv) ``raw
  audit ``portableAnchor

end F0029.Induction.Run
