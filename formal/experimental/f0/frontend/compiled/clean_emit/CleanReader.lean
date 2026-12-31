import Lean

/-! Object reader and constructor checks from ddf6e3b2b9, kept local to the
clean build. The release inventory writer is a separate tool. -/
namespace ExportRoots
open Lean

/-- Preserve numeric name components and dots inside quoted components. -/
private def name (n : Name) : Json :=
  toJson (n.components.map fun
    | .num _ k => toJson k
    | .str _ s => toJson s
    | .anonymous => Json.null)

/-- Log module origins separately from the proof audit. -/
def moduleRow (m : Name) (isModule : Bool) (imports : Array Import) (axioms : Array Name) : Json :=
  let edges := imports.map fun i =>
    Json.arr #[name i.module, toJson i.importAll, toJson i.isExported, toJson i.isMeta]
  .arr #[name m, toJson isModule, .arr edges, toJson ((axioms.qsort Name.lt).map name)]

def declaration (env : Environment) (n : Name) : IO ConstantInfo := do
  let some c := env.find? n | throw <| IO.userError s!"missing declaration {n}"
  return c

private def owner (env : Environment) (n : Name) : IO Name := do
  let some idx := env.getModuleIdxFor? n | throw <| IO.userError s!"no module for {n}"
  let some m := env.header.moduleNames[idx.toNat]? | throw <| IO.userError "bad module index"
  return m

/-- Follow declaration dependencies, including theorem values only
in the proof audit. Include the structure named by a kernel projection. -/
private def dependencies (c : ConstantInfo) (proofs : Bool) : IO NameSet := do
  let refs ← IO.mkRef ({} : NameSet)
  let add := fun n => refs.modify (·.insert n)
  let visit := fun (e : Expr) => e.forEach fun
    | .const n _ | .proj n _ _ => add n
    | _ => pure ()
  visit c.type
  match c with
  | .thmInfo d => if proofs then visit d.value
  | .defnInfo d => visit d.value
  | .opaqueInfo d => visit d.value
  | .inductInfo d => (d.all ++ d.ctors).forM add
  | .ctorInfo d => add d.induct
  | .recInfo d =>
    d.all.forM add
    for r in d.rules do
      add r.ctor
      visit r.rhs
  | .axiomInfo _ | .quotInfo _ => pure ()
  refs.get

structure Trace where
  names : Array Name
  failure : Option String

-- Same six pinned interfaces as the release proof audit. That audit checks
-- incoming uses (including erasure of opaqueId and independence of the
-- compacting hash). Require the library module as well as the name here.
private def formatter := mkPrivateNameCore `Init.Data.Format.Basic `Std.Format.be

private def safetyLibrary : List (Name × Name) := [
  (formatter, `Init.Data.Format.Basic),
  (`String.Internal.length, `Init.Data.String.Bootstrap),
  (`String.Internal.pushn, `Init.Data.String.Bootstrap),
  (`String.Internal.append, `Init.Data.String.Bootstrap),
  (`Lean.opaqueId, `Init.Core),
  (`mixHash, `Init.Prelude)]

/-- Breadth first, retaining a shortest dependency path for diagnostics.
Collect all failures even when the first one already blocks emission. -/
def closure (env : Environment) (roots : List Name) (proofs : Bool) (safety := false) : IO Trace := do
  let mut seen : NameSet := {}
  let mut todo : Array (Name × List Name) := roots.toArray.map (·, [])
  let mut i := 0
  let mut names := #[]
  let mut axioms := #[]
  let mut failure : Option String := none
  let scope := if proofs then "proofs" else "statements"
  while let some (n, path) := todo[i]? do
    i := i + 1
    if seen.contains n then continue
    seen := seen.insert n
    let c ← declaration env n
    if c.isAxiom then axioms := axioms.push n
    -- Lean.Compiler.LCNF.declIsNotUnsafe distinguishes an opaque kernel
    -- face with a compiler companion from ordinary total recursion.
    let isOpaque := c matches .opaqueInfo _
    let companion := isOpaque && (env.find? (Compiler.mkUnsafeRecName n)).isSome
    let mut listed := false
    if isOpaque && (safety || companion) then
      let m ← owner env n
      listed := safetyLibrary.contains (n, m)
      if listed && safety then IO.println s!"PINNED {m} {n}"
    let problem :=
      if c.isUnsafe then some s!"unsafe declaration {n}"
      else if c.isPartial || (companion && !(listed && n == formatter)) then some s!"partial declaration {n}"
      else if isOpaque && safety && !listed then some s!"unlisted opaque declaration {n}"
      else if c.isAxiom && ![``propext, ``Quot.sound, ``Classical.choice].contains n then
        some s!"unaccounted axiom {n}"
      else none
    if let some msg := problem then
      if failure.isNone then failure := some msg
      let route := String.intercalate " -> " ((n :: path).reverse.map toString)
      IO.println s!"DEPENDENCY {scope} {msg}: {route}"
    names := names.push n
    for dep in (← dependencies c proofs).toList do
      unless seen.contains dep do todo := todo.push (dep, n :: path)
  IO.println s!"AXIOMS {scope} declarations={names.size} {axioms.qsort Name.lt}"
  return ⟨names.qsort Name.lt, failure⟩

structure Layout where
  lib : System.FilePath
  stdlib : System.FilePath
  project : NameSet

/-- The build supplies the project module list separately from the object. -/
def origin (layout : Layout) (m : Name) : IO System.FilePath := do
  let dir := if layout.project.contains m then layout.lib else layout.stdlib
  let expected := modToFilePath (← IO.FS.realPath dir) m "olean"
  let path ← IO.FS.realPath (← findOLean m)
  unless path == expected do throw <| IO.userError s!"shadowed module {m}: {path}"
  return path

def readModule (layout : Layout) (mod : Name) : IO Environment := do
  for m in layout.project.toList do
    if [`Init, `Std, `Lean].any (·.isPrefixOf m) then
      throw <| IO.userError s!"reserved project module {m}"
  unless layout.project.contains mod do throw <| IO.userError s!"unstaged module {mod}"
  discard <| origin layout mod
  -- Inspect serialized entries directly. Do not enable candidate initializers.
  let env ← importModules #[{ module := mod }] {} (loadExts := false) (level := .private)
  for m in layout.project.toList do
    unless env.header.moduleNames.contains m do throw <| IO.userError s!"unloaded project module {m}"
  for m in env.header.moduleNames, data in env.header.moduleData do
    IO.println s!"ORIGIN {m} {← origin layout m}"
    if layout.project.contains m then
      let axs := data.constants.filterMap fun c => if c.isAxiom then some c.name else none
      IO.println s!"MODULE {(moduleRow m data.isModule data.imports axs).compress}"
  return env

/-- Report the compiler substitutions separately from the kernel declarations.
Include the equality proofs in the audit even if the root does not use them. -/
def replacements (env : Environment) (project : NameSet) : IO (Array Name) := do
  let mut names := #[]
  for m in env.header.moduleNames, i in [:env.header.moduleNames.size] do
    unless project.contains m do continue
    for entry in Compiler.CSimp.ext.ext.getModuleEntries env i do
      let .global e := entry | throw <| IO.userError s!"scoped csimp in {m}"
      let c ← declaration env e.thmName
      let some (_, .const lhs us, .const rhs vs) := c.type.eq?
        | throw <| IO.userError s!"malformed csimp {e.thmName}"
      unless c.isTheorem && lhs == e.fromDeclName && rhs == e.toDeclName && us == vs do
        throw <| IO.userError s!"mismatched csimp {e.thmName}"
      IO.println s!"CSIMP {m} {e.thmName} {lhs} -> {rhs}"
      names := names.push e.thmName
  return names

/-- Private .olean and IR entries may coincide for non-module imports. -/
private def entries {α : Type} [BEq α] (attr : ParametricAttribute α)
    (env : Environment) (i : ModuleIdx) : Array (Name × α) :=
  let main := attr.ext.getModuleEntries env i
  main ++ (attr.ext.getModuleIREntries env i).filter (!main.contains ·)

/-- Data for the separate runtime inventory. Neither proof dependencies nor
the ca1861b486 wire format include an unsafe implementation as a proof. -/
structure ConstructorIndex where
  moduleName : Name
  ind : InductiveVal
  kernel : DefinitionVal
  impl : DefinitionVal

open Meta in
/-- Reconstruct the three expressions in Lean 4.37's
Lean/Meta/Constructions/CtorIdx.lean (mkCtorIdx, mkCtorIdxImpl).
mkArrow generates a fresh hygienic name. Reuse just that binder name from
the type, never a domain, range, motive, alternative or body. -/
private def rebuild (t : InductiveVal) (arg : Name) : MetaM (Expr × Expr × Expr) := do
  if ← isPropFormerType t.type then throwError "propositional inductive {t.name}"
  let us := t.levelParams.map mkLevelParam
  let arity := t.numParams + t.numIndices
  let nat := mkConst ``Nat
  forallBoundedTelescope t.type arity fun xs _ => withImplicitBinderInfos xs do
    unless xs.size == arity do throwError "wrong arity {t.name}"
    let params : Array Expr := xs[:t.numParams]
    let indices : Array Expr := xs[t.numParams:]
    let ty := mkAppN (mkConst t.name us) xs
    let arrow ← mkForallFVars xs (mkForall arg .default ty nat)
    let kernel ← withLocalDeclD `x ty fun x => do
      let motive ← mkLambdaFVars (indices.push x) nat
      let casesOn := mkConst (mkCasesOnName t.name) (.one :: us)
      let mut body := mkApp (mkAppN (mkApp (mkAppN casesOn params) motive) indices) x
      for ctor in t.ctors, i in [:t.numCtors] do
        let c ← getConstInfoCtor ctor
        unless c.induct == t.name && c.cidx == i && !c.isUnsafe do
          throwError "wrong constructor {ctor}"
        let fields ← instantiateForall c.type params
        let alt ← forallBoundedTelescope fields c.numFields fun ys _ => do
          unless ys.size == c.numFields do throwError "wrong field count {ctor}"
          mkLambdaFVars ys (mkRawNatLit i)
        body := mkApp body alt
      mkLambdaFVars (xs.push x) body
    let impl ← forallTelescope arrow fun args _ => do
      let some x := args.back? | throwError "missing discriminant {t.name}"
      let domain ← inferType x
      mkLambdaFVars args (mkApp2 (mkConst ``getObjTagNat [← getLevel domain]) domain x)
    return (arrow, kernel, impl)

private def arrowBinder : Nat → Expr → Option Name
  | 0, .forallE n _ _ .default => some n
  | k+1, .forallE _ _ body _ => arrowBinder k body
  | _, _ => none

/-- Require the entry, type and both definitions to belong to the very
same staged module. Structural equality includes binder names and metadata. -/
private def checkIndex (env : Environment) (m a b : Name) : IO (Except String ConstructorIndex) := do
  let other := s!"project implemented_by {a} in {m}"
  let .str t "ctorIdx" := a | return .error other
  unless b == a ++ `_impl do return .error other
  let some (.inductInfo ind) := env.find? t | return .error s!"not an inductive {t}"
  for n in [t, a, b] do
    unless (← owner env n) == m do return .error s!"different module {a} in {m}"
  if ind.numCtors == 1 then return .error s!"single constructor {t}"
  if ind.numCtors < 2 || ind.isUnsafe || Compiler.LCNF.isRuntimeBuiltinType t then
    return .error s!"unsupported inductive {t}"
  let casesOn := mkCasesOnName t
  let some (.defnInfo casesDecl) := env.find? casesOn | return .error s!"missing casesOn {t}"
  unless casesDecl.levelParams.length == ind.levelParams.length + 1 &&
      (← owner env casesOn) == m && (← owner env ``getObjTagNat) == `Init.Prelude do
    return .error s!"wrong eliminator or runtime origin {t}"
  -- For multiple constructors Lean always builds casesOn from the recursor.
  -- A call to a hand-written eliminator of the right type would not suffice.
  let .ok (.defnDecl casesExpected) := mkCasesOnImp env.toKernelEnv t
    | return .error s!"cannot reconstruct casesOn {t}"
  unless casesDecl.safety == .safe && casesDecl.levelParams == casesExpected.levelParams &&
      Expr.equal casesDecl.type casesExpected.type && Expr.equal casesDecl.value casesExpected.value do
    return .error s!"changed casesOn {t}"
  for n in ind.ctors do
    unless (← owner env n) == m do return .error s!"different constructor module {n}"
  let some (.defnInfo kernel) := env.find? a | return .error other
  let some (.defnInfo impl) := env.find? b | return .error other
  unless kernel.safety == .safe && impl.safety == .unsafe &&
      (env.find? (Compiler.mkUnsafeRecName b)).isNone &&
      (env.find? (Compiler.mkUnsafeRecName a)).isNone do return .error other
  unless impl.levelParams == ind.levelParams && Expr.equal impl.type kernel.type do
    return .error s!"implementation type {b}"
  let some arg := arrowBinder (ind.numParams + ind.numIndices) kernel.type
    | return .error s!"kernel type {a}"
  unless arg.hasMacroScopes && arg.eraseMacroScopes == `x && kernel.levelParams == ind.levelParams do
    return .error s!"kernel binder or levels {a}"
  let ((ty, lhs, rhs), _, _) ← (rebuild ind arg).toIO
    { fileName := "<constructor index>", fileMap := default } { env }
  unless Expr.equal ty kernel.type do return .error s!"kernel type {a}"
  unless Expr.equal lhs kernel.value do return .error s!"kernel body {a}"
  unless Expr.equal rhs impl.value do return .error s!"implementation body {b}"
  return .ok ⟨m, ind, kernel, impl⟩

/-- Index by the module that *recorded* an attribute, not the owner of its
subject. This catches entries installed by a later module and private or
unused declarations. Import at private level without running initializers. -/
def projectIssues (env : Environment) (project : NameSet) : IO (Array String × Array ConstructorIndex) := do
  let mut generated := #[]
  let mut issues := #[]
  for m in env.header.moduleNames, data in env.header.moduleData, i in [:env.header.moduleNames.size] do
    unless project.contains m do continue
    for (n, target) in entries Compiler.implementedByAttr env i do
      IO.println s!"IMPLEMENTATION {m} {n} -> {target}"
      match ← checkIndex env m n target with
      | .error reason => issues := issues.push reason
      | .ok entry => generated := generated.push entry
    for (n, _) in entries externAttr env i do
      issues := issues.push s!"project extern {n} in {m}"
    for (n, _) in entries exportAttr env i do
      issues := issues.push s!"project export {n} in {m}"
    for (kind, attr) in [("init", regularInitAttr), ("builtin_init", builtinInitAttr)] do
      for (n, _) in entries attr env i do
        issues := issues.push s!"project {kind} {n} in {m}"
    for c in data.constants do
      -- Discard compiler recursion companions during replay. Only the
      -- reconstructed constructor indices may carry other unsafe bodies.
      if c.isUnsafe && (Compiler.isUnsafeRecName? c.name).isNone &&
          !generated.any (fun entry => entry.impl.name == c.name) then
        issues := issues.push s!"project unsafe {c.name} in {m}"
      if c matches .opaqueInfo _ then issues := issues.push s!"project opaque {c.name} in {m}"
  return (issues, generated)

end ExportRoots
