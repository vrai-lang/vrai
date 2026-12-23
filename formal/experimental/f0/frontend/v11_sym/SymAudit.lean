import V11FastAudit

/-!
# Audit of a symbolic root

Everything `V11FastAudit` asks, which rules out searches and the modules that write hints. In
addition a symbolic root must not fall back on a state set or on starts that were listed, and it
must bind the loader and the starts as `Sym.safe` does.
-/

open Lean F0029.B0.V1.Inventory

/-- Modules that propose symbolic certificates. -/
def symHintModules : List Name := [`SymHint]

/-- Proofs by a list of states. -/
def closures : List Name :=
  [`F0.V11.closed_safe, `F0.V11.safe, `F0.V11.closedC, `F0.V11.safeC, `F0.V11.Fast.safe,
   `F0.V11.FastC.closed, `F0.V11.FastC.safe]

/-- What every symbolic root goes through. -/
def symNeeds : List Name :=
  [`F0.V11.Sym.safe, `F0.V11.Sym.init_sound, `F0.V11.Sym.check_sound, `F0.V11.Sym.step_sound,
   `F0.V11.Loads.AroundC, `F0.V11.Loads.boundC]

def auditSym (root : Name) (needs : List Name) (file : String) : Inspect Unit := do
  let env ← getEnv
  auditFast root (symNeeds ++ needs) file
  let used ← constants env root
  for n in closures do
    if used.contains n then throwError "{root} uses the closure theorem {n}"
  for n in used.toList do
    if let some i := env.getModuleIdxFor? n then
      if symHintModules.contains env.header.moduleNames[i.toNat]! then
        throwError "{root} uses {n} from a hint module"
  for (m, _) in ← imports env root do
    if symHintModules.contains m then throwError "{root} imports the hint module {m}"
  logInfo m!"SYMBOLIC {root}: closures 0"
