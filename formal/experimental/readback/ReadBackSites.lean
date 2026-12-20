import ReadBackCatalog
import ReadBackProduced

namespace F0029.RustSearch.ReadBack.Tests
open Lean

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 8000000

deriving instance Lean.ToExpr for Keyed.ExtraSites
deriving instance Lean.ToExpr for Frame.Ref

elab "written% " role:str : term => do
  let some e := Keyed.produce SourceSem.Fixtures.writeRead role.getString
    | throwError "evidence refused"
  let [r] := e.core.source.frame.header.invs | throwError "not one request"
  return Lean.toExpr r

/-- Keep the extra IR sites with the result of the ordinary packet decoder.
    Both projections come from a single parse, in the B3 quotation boundary. -/
private def withSites (raw : Json) : Except String (Packet × Keyed.ExtraSites) := do
  let p ← decode raw
  let ir ← raw.getObjVal? "program"
  let model ← (← ir.getObjVal? "model").getObjValAs? CertifiedRun.Site "span"
  let ts : List Json ← ir.getObjValAs? _ "types"
  let types ← ts.mapM fun t => do
    let k ← t.getObjVal? "kind"
    let site ← t.getObjValAs? CertifiedRun.Site "span"
    if (k.getObjVal? "Atoms").isOk then return (site,[])
    return (site,(← CertifiedRun.declarations k "Struct").toList)
  let localSites := fun k => do
    let ds : List Json ← ir.getObjValAs? _ k
    ds.mapM fun d => do return (← CertifiedRun.declarations d "locals").toList
  return (p,⟨model,types,← localSites "actions",← localSites "fns"⟩)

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
