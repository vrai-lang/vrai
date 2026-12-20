import ReadBackCatalog
import RustSearchQuote

namespace F0029.RustSearch.ReadBack
open Lean

deriving instance Lean.ToExpr for Keyed.ExtraSites

/-- Keep the extra IR sites with the result of the ordinary packet decoder.
    Both projections come from a single parse, in the B3 quotation boundary. -/
def withSites (raw : Json) : Except String (Packet × Keyed.ExtraSites) := do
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

end F0029.RustSearch.ReadBack
