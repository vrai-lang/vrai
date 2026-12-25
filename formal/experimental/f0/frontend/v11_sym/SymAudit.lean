import V11FastAudit

/-!
# Audit of a symbolic root

Everything `V11FastAudit` asks, which rules out searches and the modules that write hints. In
addition a symbolic root must not fall back on a state set or on starts that were listed, and it
must bind the loader and the starts as `Sym.safe` does.
-/

open Lean F0029.B0.V1.Inventory

/-- How the names of modules that propose something end here. -/
def writerEnds : List String := ["Hint", "Search", "Propose", "Proposer", "Writer"]

/-- Is this the type of a program, which takes the words of a command line? -/
def isProgram : Expr → Bool
  | .forallE _ (.app (.const ``List _) (.const ``String _)) out _ =>
    [``IO, ``EIO, ``BaseIO].any out.getAppFn.isConstOf
  | _ => false

/-- The modules that the one with this declaration is made of, and that one. -/
def madeOf (env : Environment) (n : Name) : NameSet := Id.run do
  let mut table : NameMap (Array Name) := {}
  for m in env.header.moduleNames, d in env.header.moduleData do table := table.insert m (d.imports.map (·.module))
  let some i := env.getModuleIdxFor? n | return {}
  let mut seen : NameSet := {}
  let mut todo := [env.header.moduleNames[i.toNat]!]
  while let m :: rest := todo do
    todo := rest
    if seen.contains m then continue
    seen := seen.insert m
    todo := ((table.find? m).getD #[]).toList ++ todo
  return seen

/-- What the audits take for granted: the modules that the one with this declaration is made of, and those whose file is one of
the toolchain that runs here. A module of a proof can have any name, so no name says that. One without a file is not among
them. -/
def grantedBy (env : Environment) (n : Name) : IO NameSet := do
  let some bin := (← IO.appPath).parent | return madeOf env n
  let home := (bin.parent.getD bin / "lib" / "lean").toString ++ "/"
  let path ← searchPathRef.get
  let mut out := madeOf env n
  for m in env.header.moduleNames do
    if out.contains m then continue
    if let some file ← path.findWithExt "olean" m then
      if (← IO.FS.realPath file).toString.startsWith home then out := out.insert m
  return out

/-- The modules below a root that propose certificates. Such a module is a program, and nothing that a proof needs is one.
So a new one is found without a list of them, whatever its name is, and one that is no program yet by its name. The module of
the root itself may have any name. -/
def writersBelow (env : Environment) (root : Name) : Inspect (List Name) := do
  let own ← owner env root
  let below := (← imports env root).map (·.1)
  let granted ← grantedBy env ``writerEnds
  let mut found := []
  for m in env.header.moduleNames, d in env.header.moduleData do
    unless below.contains m && !granted.contains m do continue
    let program := d.constants.any fun c => c.name matches .str _ "main" || isProgram c.type
    if program || (m != own && writerEnds.any fun e => m.toString.endsWith e) then found := found ++ [m]
  return found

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
  let writers ← writersBelow env root
  for n in used.toList do
    if let some i := env.getModuleIdxFor? n then
      if writers.contains env.header.moduleNames[i.toNat]! then
        throwError "{root} uses {n} from a hint module"
  unless writers.isEmpty do throwError "{root} imports the hint module {", ".intercalate (writers.map toString)}"
  logInfo m!"SYMBOLIC {root}: closures 0"
