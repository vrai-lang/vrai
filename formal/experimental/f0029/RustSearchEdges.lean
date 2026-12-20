import RustSearchFront
import FamilyFinish

import RustSearchTraversal

namespace F0029.RustSearch.Kernel.Plain
open _root_.Surface _root_.Surface.Check Family.Decl
open Pipeline.Surface.Tr.Fragment (headerKey)
set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 2000000

/-- The proposal has no authority. Even a collision, omission, change
    of order or invented call must pass equality with the actual map. -/
elab "proposedEdges%" : term => do
  let raw ← IO.FS.readFile "rust-run.json"
  let p ← IO.ofExcept (Lean.Json.parse raw >>= decode)
  let ready ← IO.ofExcept (prepare p)
  let some (hs,_) := scheduled ready.plain | throwError "direct checker schedule required"
  let events := hs.flatMap fun h =>
    let name := headerKey (h.1,h.2.2)
    (ready.plain.refs.getD name []).map (name, ·)
  return Lean.toExpr events

def proposal : List Edge := proposedEdges%

end F0029.RustSearch.Kernel.Plain
