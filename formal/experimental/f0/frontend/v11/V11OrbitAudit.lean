import V11Audit

/-!
# Audit of an orbit proof

`auditRoot` with one more search module. `V11Audit.searchModules` belongs to another lane and does not
list `V11OrbitSearch` yet, so this checks it here.
-/

open Lean F0029.B0.V1.Inventory

def auditOrbit (root : Name) (needs : List Name) (file : String) : Inspect Unit := do
  let env ← getEnv
  for (m, _) in ← imports env root do
    if m == `V11OrbitSearch then throwError "orbit search imported under {root}"
  for n in (← constants env root).toList do
    if (`F0.V11.OrbitSearch).isPrefixOf n then throwError "orbit search used under {root}: {n}"
  auditRoot root needs file
