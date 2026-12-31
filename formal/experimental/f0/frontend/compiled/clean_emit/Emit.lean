import CleanReader
import Lean.Compiler.LCNF.Main
import Lean.Compiler.LCNF.Passes
import Lean.Compiler.LCNF.EmitC
import Lean.Compiler.LCNF.PhaseExt
import Lean.Compiler.ModPkgExt
import Lean.Replay
import Lean.Util.SCC
import Lean.Meta.Constructions.CasesOn
import Lean.Meta.Constructions.SparseCasesOn

open Lean ExportRoots Compiler.LCNF

namespace CleanEmit

-- The guard and kernel replay are adapted from the private ROOTEXTRACT projectEnv probe.
def guardModules (env : Environment) (project : NameSet) : IO Unit := do
  for m in env.header.moduleNames, i in [:env.header.moduleNames.size], data in env.header.moduleData do
    unless project.contains m do continue
    for n in passManagerExt.getModuleEntries env i ++ passManagerExt.getModuleIREntries env i do
      throw <| IO.userError s!"{m} compiler pass {n}"
    for c in data.constants do
      if c.isAxiom then throw <| IO.userError s!"{m} axiom {c.name}"
      let visit := fun (e : Expr) => e.forEach fun t => do
        if let .const n _ := t then
          if [`sorryAx, `Lean.ofReduceBool, `Lean.trustCompiler].contains n then
            throw <| IO.userError s!"{m} {c.name} uses {n}"
      visit c.type
      match c with
      | .defnInfo d => visit d.value
      | .thmInfo d => visit d.value
      | .opaqueInfo d => visit d.value
      | .recInfo d => for r in d.rules do visit r.rhs
      | _ => pure ()


-- The only import with extension initialization enabled is the pinned library.
unsafe def trusted (stdlib : System.FilePath) (native : Bool := false) : IO Environment := do
  searchPathRef.set [stdlib]
  Lean.enableInitializersExecution
  let libs : Array Lean.Import := #[{module := `Init}]
  let libs := if native then libs ++ #[{module := `Lean.Data.Json}, {module := `Std.Data.TreeMap},
    {module := `Std.Data.HashSet}] else libs
  let env ← importModules libs {} (loadExts := true)
  if ← Lean.isInitializerExecutionEnabled then throw <| IO.userError "initializers still enabled"
  return env


def replay (lib env : Environment) (project : NameSet) : IO Environment := do
  let mut kernel := lib.toKernelEnv
  for m in env.header.moduleNames, data in env.header.moduleData do
    unless project.contains m do continue
    let mut cs : Std.HashMap Name ConstantInfo := {}
    for c in data.constants do
      if (kernel.find? c.name).isSome && !c.isTheorem then throw <| IO.userError s!"duplicate {c.name}"
      if c.isUnsafe || c.isPartial then continue
      if (Compiler.isUnsafeRecName? c.name).isSome then throw <| IO.userError s!"reserved {c.name}"
      cs := cs.insert c.name c
    kernel ← kernel.replay cs
    IO.println s!"REPLAY {m} count={cs.size}"
  return (Environment.ofKernelEnv kernel).setMainModule `Clean

def runCore {α : Type} (env : Environment) (action : CoreM α) : IO (α × Environment) := do
  let (a, st) ← action.toIO
    {fileName := "<clean>", fileMap := default, maxHeartbeats := 0, maxRecDepth := 16384}
    {env}
  if st.messages.hasErrors then
    for m in st.messages.toList do IO.println (← m.toString)
    throw <| IO.userError "compiler errors"
  return (a, st.env)

/-- Release policy, independent of the attributes on the original declarations.
An entry authorizes only a checked equality between two complete functions. -/
structure Replacement where
  original : Name
  equation : Name
  expectedRhs : Name
  origin : Name
  reason : String

def replacementsForEmission : List Replacement :=
  [⟨`F0.V11.interp, `F0.V11.interp_lazy, `F0.V11.interpLazy, `V11Core,
    "eager construction of 2^40 levels overflows the stack on the two-state check"⟩]

private def requireOrigin (source : Environment) (n expected : Name) : IO Unit := do
  let some idx := source.getModuleIdxFor? n | throw <| IO.userError s!"unknown origin {n}"
  unless source.header.moduleNames[idx.toNat]? == some expected do
    throw <| IO.userError s!"wrong origin {n}, expected {expected}"

private def auditEquation (env : Environment) (eqn : Name) : IO Trace := do
  let proof ← ExportRoots.closure env [eqn] true
  if let some e := proof.failure then throw <| IO.userError e
  return proof

-- Run on the replayed kernel environment, before adding compiler companions.
def checkReplacement (source env : Environment) (rule : Replacement) : IO Name := do
  let n := rule.original
  let eqn := rule.equation
  let some (.defnInfo fn) := env.find? n | throw <| IO.userError s!"missing definition {n}"
  let some (.thmInfo thm) := env.find? eqn | throw <| IO.userError s!"missing equation {eqn}"
  unless thm.levelParams.length == fn.levelParams.length do
    throw <| IO.userError s!"universes {eqn}"
  let us := fn.levelParams.map Level.param
  let t := thm.type.instantiateLevelParams thm.levelParams us
  if t.isForall then throw <| IO.userError s!"conditional equation {eqn}"
  let some (ty, .const lhs ls, .const rhs rs) := t.eq?
    | throw <| IO.userError s!"expected whole-function equality {eqn}"
  unless lhs == n do throw <| IO.userError s!"wrong left side {eqn}"
  if rhs == n then throw <| IO.userError s!"self replacement {eqn}"
  unless ls == us && rs == us do throw <| IO.userError s!"universes {eqn}"
  let some (.defnInfo target) := env.find? rhs | throw <| IO.userError s!"missing RHS {rhs}"
  unless ty == fn.type && target.type.instantiateLevelParams target.levelParams us == fn.type do
    throw <| IO.userError s!"wrong type {eqn}"
  let proof ← auditEquation env eqn
  unless rhs == rule.expectedRhs do throw <| IO.userError s!"unexpected right side {eqn}"
  for k in [n, eqn, rhs] do requireOrigin source k rule.origin
  let axs := proof.names.filter fun k => (env.find? k).any (·.isAxiom)
  IO.println s!"APPROVED {n} via {eqn} : @{n} = @{rhs} statement={repr thm.type} axioms={axs} reason={rule.reason}"
  return rhs

/-- Only an unconditional, fully general kernel equality can supply a body.
The left side must apply the original constant to precisely the telescope. -/
def fromEquation (env : Environment) (n eqn : Name) : IO Environment := do
  let some (.defnInfo fn) := env.find? n | throw <| IO.userError s!"missing definition {n}"
  let some (.thmInfo thm) := env.find? eqn | throw <| IO.userError s!"missing equation {eqn}"
  unless thm.levelParams.length == fn.levelParams.length do
    throw <| IO.userError s!"universes {eqn}"
  let us := fn.levelParams.map Level.param
  let t := thm.type.instantiateLevelParams thm.levelParams us
  discard <| auditEquation env eqn
  if let some (_, lhs, rhs) := t.getForallBody.eq? then
    if lhs == rhs then throw <| IO.userError s!"self loop {eqn}"
  let (body, _) ← runCore env <| Meta.MetaM.run' do
    Meta.forallTelescope t fun xs e => do
      let some (_, lhs, rhs) := e.eq? | throwError "expected equality {eqn}"
      unless lhs == mkAppN (mkConst n us) xs do throwError "non-general equation {eqn}"
      let v ← Meta.mkLambdaFVars xs rhs
      unless ← Meta.isDefEq (← Meta.inferType v) fn.type do throwError "wrong type {eqn}"
      return v
  let name := Compiler.mkUnsafeRecName n
  let impl := { fn with name, value := body, safety := DefinitionSafety.unsafe, all := [name] }
  match env.toKernelEnv.addDeclCore 0 0 (.defnDecl impl) none with
  | .error _ => throw <| IO.userError s!"cannot install checked RHS {n}"
  | .ok k => return Environment.ofKernelEnv k

def fromUnfolding (source env : Environment) (n : Name) : IO Environment := do
  let eqn := n ++ `cleanEquation
  requireOrigin source eqn `Equations
  fromEquation env n eqn

def compile (env : Environment) (names : Array Name) : IO Environment := do
  let (_, next) ← runCore env (Lean.Compiler.LCNF.main names {})
  return next

def emit (env : Environment) (file : System.FilePath) : IO Unit := do
  let (c, _) ← runCore env (emitC `Clean)
  IO.FS.writeFile file c

-- Recreate the casesOn tags only from the checked inductives and the pinned
-- generator. No projection, matcher, specialization or compiler entries are imported.
def eliminators (env : Environment) (inds : Array Name) : IO Environment := do
  let mut result := env
  for n in inds do
    let key := mkCasesOnName n
    let some (.defnInfo orig) := env.find? key | continue
    let (viaProjs, _) ← runCore env (Meta.MetaM.run' (mkCasesOnViaProjs? n))
    let rebuilt ← match viaProjs with
      | some v => pure v
      | none => do
        let .ok (.defnDecl v) := mkCasesOnImp env.toKernelEnv n
          | throw <| IO.userError s!"cannot reconstruct {key}"
        pure v
    unless orig.levelParams == rebuilt.levelParams && Expr.equal orig.type rebuilt.type &&
        Expr.equal orig.value rebuilt.value do throw <| IO.userError s!"unexpected eliminator {key}"
    result := markAuxRecursor result key
  return result

-- Give the pinned generator an environment containing the replayed data types
-- and their prerequisites, but not the candidate declaration it must produce.
private def generatorEnv (env lib : Environment) (inds : Array Name) : IO Environment := do
  let mut cs : Std.HashMap Name ConstantInfo := {}
  let mut todo := inds
  for n in inds do
    for k in [mkCasesOnName n, mkCtorIdxName n] do
      if env.contains k then todo := todo.push k
  let mut i := 0
  while let some n := todo[i]? do
    i := i + 1
    if lib.contains n || cs.contains n then continue
    let some c := env.find? n | throw <| IO.userError s!"generator dependency {n}"
    cs := cs.insert n c
    todo := todo ++ c.getUsedConstantsAsSet.toList.toArray
    if let .inductInfo ind := c then todo := todo ++ (ind.all ++ ind.ctors).toArray
    if let .ctorInfo ctor := c then todo := todo.push ctor.induct
  return (Environment.ofKernelEnv (← lib.toKernelEnv.replay cs)).setMainModule `Clean

-- Recover arguments, including hygiene for the generated catch-all binder.
-- These are only proposals. All of the resulting term must match exactly.
private def sparseArgs (d : DefinitionVal) : MetaM (Name × Array Name × Name) :=
  Meta.forallTelescope d.type fun xs result => do
    let .app _ major := result | throwError "missing major"
    let some pos := xs.idxOf? major | throwError "major is not a parameter"
    let some ind := (← Meta.inferType major).getAppFn.constName? | throwError "missing inductive"
    let some last := xs.back? | throwError "missing catch-all"
    let mut ctors := #[]
    for alt in xs.extract (pos + 1) (xs.size - 1) do
      let .app _ arg := (← Meta.inferType alt).getForallBody | throwError "malformed alternative"
      let some ctor := arg.getAppFn.constName? | throwError "missing constructor"
      if ctors.contains ctor then throwError "duplicate constructor"
      ctors := ctors.push ctor
    let .fvar id := last | throwError "catch-all is not a free variable"
    return (ind, ctors, ← id.getUserName)

private def rebuildSparse (scratch : Environment) (d : DefinitionVal)
    (ind : Name) (ctors : Array Name) (binder : Name) : IO Unit := do
  let .str parent s := d.name | throw <| IO.userError "missing parent"
  let some parts := ((s.splitOn "_").drop 2).mapM String.toNat? | throw <| IO.userError "bad index"
  let idx :: parentIdxs := parts.reverse | throw <| IO.userError "no index"
  if scratch.contains d.name then throw <| IO.userError "generator name collision"
  let view := extractMacroScopes binder
  let [scope] := view.scopes | throw <| IO.userError s!"unexpected binder {repr binder}"
  let (name, st) ← (Meta.MetaM.run' (Meta.mkSparseCasesOn ind ctors)).toIO
    { fileName := "<sparse>", fileMap := default, maxHeartbeats := 0, quotContext := Name.appendCore view.imported view.ctx }
    { env := scratch, nextMacroScope := scope, auxDeclNGen := { namePrefix := parent, idx, parentIdxs } }
  unless !st.messages.hasErrors && name == d.name && isSparseCasesOn st.env name do
    throw <| IO.userError s!"generator produced {name}"
  let some (.defnInfo generated) := st.env.find? name | throw <| IO.userError "missing definition"
  unless generated.levelParams == d.levelParams && Expr.equal generated.type d.type do
    IO.println s!"BINDER {repr binder} context={repr view.ctx} imported={repr view.imported} scope={scope} next={st.nextMacroScope}"
    IO.println s!"EXPECTED {repr d.type}"
    IO.println s!"GENERATED {repr generated.type}"
    throw <| IO.userError "different type"
  unless Expr.equal generated.value d.value do
    IO.println s!"BODY comparison binder={repr binder} scope={scope} next={st.nextMacroScope} structural={generated.value == d.value}"
    throw <| IO.userError "different body"

-- The old environment is used for rejection only. Genuine generated helpers
-- have both a descriptor and a tag. Neither is copied to the compiler.
def sparseEliminators (env source lib : Environment) (names : Array Name) : IO Environment := do
  -- Later dependent types may already refer to this very helper.
  -- Use only the dependencies of the inductive under elimination.
  let mut cache : Std.HashMap Name Environment := {}
  let mut result := env
  let mut count := 0
  for n in names do
    let .str _ s := n | continue
    unless s.startsWith "_sparseCasesOn_" do continue
    if isSparseCasesOn result n then throw <| IO.userError s!"pre-marked helper {n}"
    let some (.defnInfo d) := env.find? n | throw <| IO.userError s!"missing helper {n}"
    try
      let ((ind, ctors, binder), _) ← runCore env (Meta.MetaM.run' (sparseArgs d))
      let scratch ← match cache[ind]? with
        | some clean => pure clean
        | none => generatorEnv env lib #[ind]
      cache := cache.insert ind scratch
      rebuildSparse scratch d ind ctors binder
    catch e => throw <| IO.userError s!"sparse {n}: {e}"
    if isSparseCasesOn source n && (Meta.getSparseCasesOnInfoCore source n).isNone then
      throw <| IO.userError s!"standalone project mark {n}"
    result := markSparseCasesOn result n
    count := count + 1
  IO.println s!"REBUILT sparse={count}"
  return result

def reachable (env lib : Environment) (roots : List Name) (forbidden : Array Name := #[]) :
    IO (List (List Name)) := do
  let mut graph : NameMap (List Name) := {}
  let mut todo := roots.toArray
  let mut i := 0
  while let some n := todo[i]? do
    i := i + 1
    if forbidden.contains n then throw <| IO.userError s!"checker reached support {n}"
    if graph.contains n || lib.contains n then continue
    let some c := env.find? n | throw <| IO.userError s!"unresolved {n}"
    unless c.isDefinition || (c matches .opaqueInfo _) do continue
    let (gen, _) ← runCore env (shouldGenerateCode n)
    unless gen do continue
    let impl := (env.find? (Compiler.mkUnsafeRecName n)).getD c
    let some v := impl.value? | throw <| IO.userError s!"no executable body {n}"
    let deps := v.getUsedConstantsAsSet.toList.filterMap fun k =>
      if lib.contains k then none else some ((Compiler.isUnsafeRecName? k).getD k)
    todo := todo ++ deps.toArray
    graph := graph.insert n deps
  return Lean.SCC.scc roots fun n =>
    ((graph.find? n).getD []).filter (graph.contains ·)

/-- Outside the proof, from the pinned Surface.Json source only. No opaque
support is allowed in the checked function or the proof of its statement. -/
def trustedNames : Array Name := #[
  `Surface.decodeArg, `Surface.decodeArm, `Surface.decodeBinder, `Surface.decodeBlock,
  `Surface.decodeClosureParam, `Surface.decodeExpr, `Surface.decodeExprKind, `Surface.decodeParam,
  `Surface.decodePattern, `Surface.decodePatternKind, `Surface.decodeStmt, `Surface.decodeTestValue,
  `Surface.decodeTypeExpr, `Surface.decodeTypeExprKind, `Surface.encArg, `Surface.encArm,
  `Surface.encBinder, `Surface.encBlock, `Surface.encClosureParam, `Surface.encExpr,
  `Surface.encNamedParam, `Surface.encPattern, `Surface.encStmt, `Surface.encTestValue,
  `Surface.encTypeExpr]

def excludeProofSupport (proof : ExportRoots.Trace) : IO Unit := do
  for n in trustedNames do
    if proof.names.contains n then throw <| IO.userError s!"unexpected opaque dependency {n}"

def excludeRuntimeSupport (env lib : Environment) (root : Name) : IO Unit := do
  discard <| reachable env lib [root] trustedNames

def auditSupport (env : Environment) (proof : ExportRoots.Trace) : IO Unit := do
  let (issues, idx) ← projectIssues env (.ofList [`Surface.Json])
  excludeProofSupport proof
  let support := trustedNames
  unless issues.size == support.size do
    throw <| IO.userError s!"expected {support.size} native declarations, got {issues.size}"
  let mut expected := #[]
  for n in support do
    let m := `Surface.Json
    let some i := env.getModuleIdxFor? n | throw <| IO.userError s!"missing support {n}"
    unless env.header.moduleNames[i.toNat]? == some m do
      throw <| IO.userError s!"unexpected opaque dependency {n}"
    expected := expected.push s!"project opaque {n} in {m}"
    IO.println s!"TRUSTED SUPPORT {m} {n} outside proof and checker"
  unless idx.isEmpty && issues.qsort (· < ·) == expected.qsort (· < ·) do
    throw <| IO.userError s!"native declarations {issues}"

-- The IO boundary needs the pinned graph codec, excluded from both checkers.
def installSupport (env source : Environment) : IO Environment := do
  let mut defs := []
  for n in trustedNames do
    let some (.opaqueInfo c) := env.find? n | throw <| IO.userError s!"missing opaque support {n}"
    let name := Compiler.mkUnsafeRecName n
    let some (.defnInfo d) := source.find? name | throw <| IO.userError s!"missing support {name}"
    unless d.safety == .partial && d.type == c.type && d.levelParams == c.levelParams &&
        source.getModuleIdxFor? n == source.getModuleIdxFor? name do
      throw <| IO.userError s!"mismatched support {name} safety={repr d.safety}"
    defs := d :: defs
  match env.toKernelEnv.addDeclCore 0 0 (.mutualDefnDecl defs) none with
  | .error _ => throw <| IO.userError "JSON support definitions"
  | .ok k => return Environment.ofKernelEnv k

-- Mirror LCNF.emitC's declaration set and toCName in pinned Lean. Clean
-- project declarations have no export aliases. One row per local symbol,
-- including lifted, boxed and specialized helpers. Preserve typed name parts.
def writeSymbols (env : Environment) (file : System.FilePath) (native : Bool) : IO Unit := do
  let (names, _) ← runCore env getLocalImpureDecls
  let mut rows := #[]
  let mut used : Std.HashSet String := {}
  for n in names.qsort Name.lt do
    if (getExportNameFor? env n).isSome then throw <| IO.userError s!"unexpected export {n}"
    let symbol := if n == `main then "_lean_main" else getSymbolStem env n
    if used.contains symbol then throw <| IO.userError s!"duplicate symbol {symbol}"
    used := used.insert symbol
    let parts := toJson (n.components.map fun
      | .num _ k => toJson k
      | .str _ s => toJson s
      | .anonymous => Json.null)
    let kind := if trustedNames.contains n then "support" else "local"
    rows := rows.push s!"{symbol}\t{kind}\t{parts.compress}\n"
  if native then
    for n in trustedNames ++ #[`F0.V11.Compiled.checkBytes, `F0.V11.Compiled.checkFilteredBytes, `main] do
      unless names.contains n do throw <| IO.userError s!"missing emitted symbol {n}"
  IO.FS.writeFile file (String.join rows.toList)
  IO.println s!"SYMBOLS {file.fileName} rows={rows.size}"

end CleanEmit
