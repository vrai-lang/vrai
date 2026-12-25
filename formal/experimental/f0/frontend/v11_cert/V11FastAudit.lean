import V11Audit

/-!
# Audit of a root of this lane

Everything `V11Audit` asks, which rules out searches and the reader of engine traces, and in
addition no dependence on the module that writes hints.
-/

open Lean F0029.B0.V1.Inventory

def hintModules : List Name := [`V11Hint, `V11Search, `V11RefineSearch]

def hintNames : List Name := [`F0.V11.Hint, `F0.V11.Search]

def auditFast (root : Name) (needs : List Name) (file : String) : Inspect Unit := do
  auditRoot root needs file
  let env ← getEnv
  let used ← constants env root
  for n in used.toList do
    if hintNames.any (·.isPrefixOf n) then throwError "{root} uses the hint {n}"
    if let some i := env.getModuleIdxFor? n then
      if hintModules.contains env.header.moduleNames[i.toNat]! then
        throwError "{root} uses {n} from a hint module"
  for (m, _) in ← imports env root do
    if hintModules.contains m then throwError "{root} imports the hint module {m}"
  logInfo m!"HINTS {root}: 0/0"
