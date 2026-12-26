import V11Cert
import B0V1Inventory
import Lean.Util.CollectAxioms

/-!
# Audit of a proof root

The root must rest on the three standard axioms, reach no legacy pipeline constant or import,
reach no search, and actually use the reader it claims to be about.
-/

open Lean F0029.B0.V1.Inventory

/-- Modules and namespaces that propose certificates, in this lane and in earlier ones. -/
def searchModules : List Name :=
  [`V11Search, `V11RefineSearch, `V11HandleSearch, `V11AssumeSearch, `V11AssumeHint, `V11SpecializeSearch,
   `V11TemporalSearch, `V11TemporalLinear, `V11ComposeSearch, `V11FairRefineSearch, `V11LinkImportsSearch,
   `V11BehaviorSearch, `V11OrbitSearch, `V11PastSearch, `V11BranchSearch, `V11ProbSearch, `V11FloatWire, `V11Witness,
   `V11BranchWitness,
   `FiniteSearch, `ExpandedSearch, `BoundSearch, `Witness, `LimitScan]

def searchNames : List Name :=
  [`SourceSem.reach, `SourceSem.findTrace, `F0.V11.Search, `F0.V11.OrbitSearch, `F0.V11.engineTrace, `F0.V11.decodeValue,
   `F0.V11.engineLasso, `F0.V11.encodeValue, `F0.V11.lassoReport, `F0.V11.failingReport,
   `SourceSem.search, `SourceSem.explore,
   `Frontend.Finite.propose, `Frontend.Expanded.propose, `Frontend.Expanded.search,
   `Frontend.BoundFinite.bfs, `Frontend.BoundFinite.propose]

/-- Other readers. A v1.1 result must not lean on the frozen fragment's loader. -/
def otherReaders : List Name :=
  [``SourceSem.load, ``SourceSem.readFrame, ``F0.Loading.read, ``SemSystemV2.lower]

def auditRoot (root : Name) (needs : List Name) (file : String) : Inspect Unit := do
  let env ← getEnv
  let axs ← collectAxioms root
  for ax in axs do
    unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "unexpected axiom {ax}"
  requireClean root file
  let used ← constants env root
  let mut found : Nat := 0
  for n in used.toList do
    if searchNames.any (·.isPrefixOf n) || otherReaders.contains n then found := found + 1
    if let some i := env.getModuleIdxFor? n then
      if searchModules.contains env.header.moduleNames[i.toNat]! then found := found + 1
  let mut loaded : Nat := 0
  for (m, _) in ← imports env root do
    if searchModules.contains m then loaded := loaded + 1
  unless found == 0 && loaded == 0 do
    throwError "search or second reader under {root}: {found} constants, {loaded} imports"
  for n in needs do
    unless used.contains n do throwError "{root} does not use {n}"
  logInfo m!"AUDIT {root}: axioms {axs.toList}, legacy 0/0, search {found}/{loaded}"
