import ReadBackProposals
import ReadBackDecode
import ReadBackCatalog
import ReadBackProduced

namespace F0029.RustSearch.ReadBack.Tests
open Lean

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 8000000

elab "retainedSites% " role:str : term => do
  let raw ← IO.FS.readFile (System.FilePath.mk role.getString / "rust-run.json")
  return toExpr (← IO.ofExcept (Json.parse raw >>= withSites))

def tailWire := retainedSites% "tail"
def zeroWire := retainedSites% "zero"

theorem declarations :
    tailWire.1 = tail ∧ zeroWire.1 = zero ∧
    Keyed.catalog tail tailWire.2 tailCore.layout = some () ∧
    Keyed.catalog zero zeroWire.2 zeroCore.layout = some () := by
  exact ⟨by kernel_rfl,by kernel_rfl,by kernel_rfl,by kernel_rfl⟩

end F0029.RustSearch.ReadBack.Tests
