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
   `F0.V11.FastC.closed, `F0.V11.FastC.safe, `F0.V11.safeS, `F0.V11.StepContext.holds_tree, `F0.V11.insideC,
   `F0.V11.inside, `F0.V11.Held, `F0.V11.safeR, `F0.V11.closedR, `F0.V11.holds_tree, `F0.V11.Refines]

/-- What every symbolic root goes through. -/
def symNeeds : List Name :=
  [`F0.V11.Sym.covers, `F0.V11.Sym.init_sound, `F0.V11.Sym.check_sound, `F0.V11.Sym.step_sound,
   `F0.V11.Loads.AroundC, `F0.V11.Loads.boundC]

/-- What a root whose source has step properties goes through as well. The two loads are bound apart, so neither may
be missing. -/
def edgeTable : List Name :=
  [`F0.V11.Sym.safeS, `F0.V11.Sym.edge_sound, `F0.V11.Sym.AroundS, `F0.V11.Sym.boundS,
   `F0.V11.readS, `F0.V11.readS_of, `F0.V11.StepContext.judge, `F0.V11.StepContext.judge_starts,
   `F0.V11.StepContext.holds_within]

def edgeNeeds : List Name := `StepStatementV11.claim :: edgeTable

/-- What a root about refinements goes through as well: every request from the source with its own table, the states,
the starts and the raw steps. -/
def refineNeeds : List Name :=
  [`F0.V11.Sym.AroundR, `F0.V11.Sym.boundR, `F0.V11.Sym.MapCheck.holds, `F0.V11.Sym.seenGoal_sound,
   `F0.V11.Sym.openedGoal_sound, `F0.V11.Sym.movedGoal_sound, `F0.V11.placed, `F0.V11.readR, `F0.V11.readR_of,
   `F0.V11.Refined.holds_within, `F0.V11.safeR_of_safeS, `RefineStatementV11.claim]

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
