import SymAudit

/-!
# Audit of a ranking root

Everything `auditSym` asks. In addition the root must bind the ranking to the source, go through every check of
`RankSym` and through the proof that the obligations are enough, and use neither writer.
-/

open Lean F0029.B0.V1.Inventory

/-- Modules that propose certificates of rankings. -/
def rankHintModules : List Name := [`RankHint]

def rankNeeds : List Name :=
  [`F0.V11.rankedOf, `F0.V11.Ranked.Owes, `F0.V11.Ranked.Owes.holds, `F0.V11.Ranked.Owes.leads,
   `F0.V11.Ranked.Owes.closed, `F0.V11.Ranked.Owes.agrees, `F0.V11.Sym.owes, `F0.V11.Sym.restGoal_sound,
   `F0.V11.Sym.closes_sound, `F0.V11.Sym.lowers_sound, `F0.V11.Sym.offers_sound, `F0.V11.Sym.live,
   `RankingStatementV11.claim]

def auditRank (root : Name) (needs : List Name) (file : String) : Inspect Unit := do
  auditSym root (rankNeeds ++ needs) file
  let env ← getEnv
  for n in (← constants env root).toList do
    if let some i := env.getModuleIdxFor? n then
      if rankHintModules.contains env.header.moduleNames[i.toNat]! then
        throwError "{root} uses {n} from a writer"
  for (m, _) in ← imports env root do
    if rankHintModules.contains m then throwError "{root} imports the writer {m}"
  logInfo m!"RANKED {root}"
