import Lean

/-! F0031 proof-side extraction, adapted from 93a1796d3a. Same records as
formal/SpecFreeze.lean. Import no project code in the auditor. Saved compiler
forms cannot attest inlined substitutions. Only kernel terms enter replay,
and no project code is emitted here. -/
namespace ExportRoots
open Lean

/-- Preserve numeric name components and dots inside quoted components. -/
private def name (n : Name) : Json :=
  toJson (n.components.map fun
    | .num _ k => toJson k
    | .str _ s => toJson s
    | .anonymous => Json.null)

private def level : Level → Json
  | .zero => .str "zero"
  | .succ u => .arr #[.str "succ", level u]
  | .max u v => .arr #[.str "max", level u, level v]
  | .imax u v => .arr #[.str "imax", level u, level v]
  | .param n => .arr #[.str "param", name n]
  | .mvar m => .arr #[.str "mvar", name m.name]

/-- Number nodes in first postorder. Structural memoization keeps shared
kernel terms small without depending on pointer identity or table order. -/
private structure Nodes where
  seen : Std.HashMap ExprStructEq Nat := {}
  rows : Array Json := #[]

private partial def node (e : Expr) : StateM Nodes Nat := do
  if let some i := (← get).seen[(⟨e⟩ : ExprStructEq)]? then return i
  let row : Array Json ← match e with
    | .bvar i => pure #[.str "bound", toJson i]
    | .fvar v => pure #[.str "free", name v.name]
    | .mvar v => pure #[.str "meta", name v.name]
    | .sort u => pure #[.str "sort", level u]
    | .const n us => pure #[.str "const", name n, toJson (us.map level)]
    | .app f a => pure #[.str "app", toJson (← node f), toJson (← node a)]
    | .lam n t b bi => pure #[.str "lam", name n, .str (reprStr bi), toJson (← node t), toJson (← node b)]
    | .forallE n t b bi => pure #[.str "forall", name n, .str (reprStr bi), toJson (← node t), toJson (← node b)]
    | .letE n t v b d => pure #[.str "let", name n, toJson d, toJson (← node t), toJson (← node v), toJson (← node b)]
    | .lit (.natVal n) => pure #[.str "nat", toJson n]
    | .lit (.strVal s) => pure #[.str "str", .str s]
    | .mdata _ b => return ← node b
    | .proj n i b => pure #[.str "proj", name n, toJson i, toJson (← node b)]
  let i := (← get).rows.size
  modify fun s => ⟨s.seen.insert ⟨e⟩ i, s.rows.push (.arr row)⟩
  return i

private def term (e : Expr) : Json :=
  .arr (((node e).run {}).2.rows)

private def payload (c : ConstantInfo) : Json :=
  match c with
  | .thmInfo _ => .str "theorem"
  | .defnInfo d => .arr #[.str "definition", .str (reprStr d.safety), term d.value]
  | .opaqueInfo d => .arr #[.str "opaque", term d.value]
  | .axiomInfo _ => .str "axiom"
  | .quotInfo q => .arr #[.str "quot", .str (match q.kind with
      | .type => "type" | .ctor => "ctor" | .lift => "lift" | .ind => "ind")]
  | .inductInfo d => .arr #[.str "inductive", toJson (d.all.map name), toJson (d.ctors.map name),
      toJson d.numParams, toJson d.numIndices, toJson d.numNested, toJson d.isRec, toJson d.isReflexive]
  | .ctorInfo d => .arr #[.str "constructor", name d.induct, toJson d.cidx, toJson d.numParams, toJson d.numFields]
  | .recInfo d => .arr #[.str "recursor", toJson (d.all.map name), toJson d.numParams, toJson d.numIndices,
      toJson d.numMotives, toJson d.numMinors, toJson d.k,
      toJson (d.rules.map fun r => Json.arr #[name r.ctor, toJson r.nfields, term r.rhs])]

/-- Rust's ModuleRow and DeclarationRow. Keep paths and the proof audit out of
the wire stream. Theorem payloads contain no proof or proof-derived digest. -/
def moduleRow (m : Name) (isModule : Bool) (imports : Array Import) (axioms : Array Name) : Json :=
  let edges := imports.map fun i =>
    Json.arr #[name i.module, toJson i.importAll, toJson i.isExported, toJson i.isMeta]
  .arr #[name m, toJson isModule, .arr edges, toJson ((axioms.qsort Name.lt).map name)]

def declarationRow (m : Name) (c : ConstantInfo) : Json :=
  .arr #[name m, name c.name, toJson (c.levelParams.map name), toJson c.isUnsafe,
    term c.type, payload c]

def declaration (env : Environment) (n : Name) : IO ConstantInfo := do
  let some c := env.find? n | throw <| IO.userError s!"missing declaration {n}"
  return c

private def owner (env : Environment) (n : Name) : IO Name := do
  let some idx := env.getModuleIdxFor? n | throw <| IO.userError s!"no module for {n}"
  let some m := env.header.moduleNames[idx.toNat]? | throw <| IO.userError "bad module index"
  return m

def checkRoot (env : Environment) (mod n : Name) : IO ConstantInfo := do
  let c ← declaration env n
  unless (← owner env n) == mod do throw <| IO.userError s!"wrong module for {n}"
  match c with
  | .thmInfo _ => return c
  | _ => throw <| IO.userError s!"unsupported root declaration {n}"

/-- Follow the fields serialized by declarationRow, plus theorem values only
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
  violations : Array (Name × String)

private def printer := mkPrivateNameCore `Init.Data.Format.Basic `Std.Format.be
private def prettyState :=
  mkPrivateNameCore `Init.Data.Format.Basic `Std.Format.instMonadPrettyFormatStateMState

/-- Only these interfaces from pinned Init. Kernel replay checks the actual
proofs without looking through them. No equation about an opaque primitive
is assumed. The recipe also rechecks compact's equality for every mixer. -/
private def pinnedOpaque := [printer, `String.Internal.append, `String.Internal.length,
  `String.Internal.pushn, `Lean.opaqueId, `mixHash]

/-- Check every incoming edge, even after visiting the target. The opaqueId
uses must be erased. A reference in a theorem's type would not suffice. -/
private def checkUse (c : ConstantInfo) (dep : Name) : IO Unit := do
  let n := c.name
  let valid : Bool ← if dep == `Lean.opaqueId then do
      let signature ← dependencies c false
      pure (c.isTheorem && !signature.contains dep)
    else pure <|
      if dep == `mixHash then n == mkPrivateNameCore `V11System `F0.V11.startHash
      else if dep == `String.Internal.length then n == prettyState || n == `Std.Format.bracket
      else if dep == `String.Internal.pushn then n == prettyState
      else if dep == printer then n == `Std.Format.prettyM
      else if dep == `String.Internal.append then n == prettyState || n == `mkPanicMessageWithDecl
      else if dep == prettyState || dep == `Std.Format.prettyM then n == `Std.Format.pretty
      else if dep == `Std.Format.pretty then n == `reprStr
      else if dep == `reprStr then n == `Frontend.Integrated.models
      else if dep == `mkPanicMessageWithDecl then n == `panicWithPosWithDecl
      else true
  unless valid do throw <| IO.userError s!"forbidden library use {n} -> {dep}"

/-- Breadth first, with a shortest witness per declaration.
Complete both inventories even on rejection. A failed policy can produce
diagnostics only, never the ordinary output files or a successful exit. -/
def closure (env : Environment) (roots : List Name) (proofs : Bool) : IO Trace := do
  let mut seen : NameSet := {}
  let mut todo : Array (Name × List Name) := roots.toArray.map (·, [])
  let mut i := 0
  let mut names := #[]
  let mut axioms := #[]
  let mut violations := #[]
  let scope := if proofs then "proofs+csimp" else "statements"
  while let some (n, path) := todo[i]? do
    i := i + 1
    if seen.contains n then continue
    seen := seen.insert n
    let c ← declaration env n
    if c.isAxiom then axioms := axioms.push n
    -- Lean.Compiler.LCNF.declIsNotUnsafe distinguishes an opaque kernel
    -- face with a compiler companion from ordinary total recursion.
    let allowed := pinnedOpaque.contains n
    if allowed then
      unless ((c matches .opaqueInfo _) || (n == printer && c.isPartial)) && !c.isUnsafe do
        throw <| IO.userError s!"expected opaque library interface {n}"
      IO.println s!"LIBRARY {scope} {n}"
    let problem :=
      if allowed then none
      else if c.isPartial || ((c matches .opaqueInfo _) &&
          (env.find? (Compiler.mkUnsafeRecName n)).isSome) then some s!"partial declaration {n}"
      else if c matches .opaqueInfo _ then some s!"opaque declaration {n}"
      else if c.isUnsafe then some s!"unsafe declaration {n}"
      else if c.isAxiom && ![``propext, ``Quot.sound, ``Classical.choice].contains n then
        some s!"unaccounted axiom {n}"
      else none
    if let some msg := problem then
      let route := String.intercalate " -> " ((n :: path).reverse.map toString)
      violations := violations.push (n, msg)
      IO.println s!"DEPENDENCY {scope} {msg}: {route}"
    names := names.push n
    for dep in (← dependencies c proofs).toList do
      checkUse c dep
      unless seen.contains dep do todo := todo.push (dep, n :: path)
  IO.println s!"AXIOMS {scope} declarations={names.size} {axioms.qsort Name.lt}"
  return ⟨names.qsort Name.lt, violations⟩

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

def readProject (layout : Layout) (mods : List Name) : IO Environment := do
  for m in layout.project.toList do
    if [`Init, `Std, `Lean].any (·.isPrefixOf m) then
      throw <| IO.userError s!"reserved project module {m}"
  for mod in mods do
    unless layout.project.contains mod do throw <| IO.userError s!"unstaged module {mod}"
    discard <| origin layout mod
  -- Inspect serialized entries directly. Do not enable candidate initializers.
  let env ← importModules (mods.toArray.map fun m => { module := m }) {} (loadExts := false) (level := .private)
  for m in layout.project.toList do
    unless env.header.moduleNames.contains m do throw <| IO.userError s!"unloaded project module {m}"
  for m in env.header.moduleNames do
    discard <| origin layout m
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
private def checkIndex (env : Environment) (m a b : Name) : IO (Except String Unit) := do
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
  let ((ty, lhs, rhs), _, _) ← try
    (rebuild ind arg).toIO { fileName := "<constructor index>", fileMap := default } { env }
  catch e => return .error s!"rebuild {a}: {e}"
  unless Expr.equal ty kernel.type do return .error s!"kernel type {a}"
  unless Expr.equal lhs kernel.value do return .error s!"kernel body {a}"
  unless Expr.equal rhs impl.value do return .error s!"implementation body {b}"
  return .ok ()

/-- Index by the module that *recorded* an attribute, not the owner of its
subject. This catches entries installed by a later module and private or
unused declarations. Import at private level without running initializers. -/
def projectIssues (env : Environment) (project : NameSet) : IO (Array String × Array Name) := do
  let mut generated := #[]
  let mut issues := #[]
  for m in env.header.moduleNames, data in env.header.moduleData, i in [:env.header.moduleNames.size] do
    unless project.contains m do continue
    let passes := Compiler.LCNF.passManagerExt
    for pass in passes.getModuleEntries env i ++ passes.getModuleIREntries env i do
      issues := issues.push s!"compiler pass {pass} in {m}"
    for (n, target) in entries Compiler.implementedByAttr env i do
      match ← checkIndex env m n target with
      | .error reason => issues := issues.push reason
      | .ok _ => generated := generated.push n
    for (n, _) in entries externAttr env i do
      issues := issues.push s!"project extern {n} in {m}"
    for (n, _) in entries exportAttr env i do
      issues := issues.push s!"project export {n} in {m}"
    for (kind, attr) in [("init", regularInitAttr), ("builtin_init", builtinInitAttr)] do
      for (n, _) in entries attr env i do
        issues := issues.push s!"project {kind} {n} in {m}"
    for c in data.constants do
      if c.isAxiom then issues := issues.push s!"project axiom {c.name} in {m}"
      if c matches .opaqueInfo _ then issues := issues.push s!"project opaque {c.name} in {m}"
      -- Local csimp entries are not serialized. Check even unused private
      -- proofs (including their types) in every imported project module.
      let deps ← dependencies c true
      for n in [`sorryAx, `Lean.ofReduceBool, `Lean.trustCompiler] do
        if deps.contains n then issues := issues.push s!"{m} {c.name} uses {n}"
    for edge in data.imports do
      unless project.contains edge.module || edge.module == `Init do
        issues := issues.push s!"prohibited import {m} -> {edge.module}"
  return (issues, generated)


-- The caller cannot narrow the set or exchange two declarations.
def roots : List (Name × Name) := [
  (`CheckBytes, `F0.V11.Compiled.checkBytes_sound),
  (`CheckFilteredBytes, `F0.V11.Compiled.checkFilteredBytes_sound),
  (`Route, `F0.V11.Compiled.Routing.route_sound),
  (`CheckFilteredBytes, `F0.V11.Compiled.filteredResult_of_ok),
  (`CheckConstrained, `F0.V11.Compiled.checkConstrained_sound),
  (`CheckConstrained, `F0.V11.Compiled.checkConstrained_exclusive)]

private def expectedCSimp := #[`F0.V11.toSet_eq_toSetTR, `F0.V11.dedup_eq_dedupTR,
  `F0.V11.runs_eq_runsTR, `F0.V11.gather_eq_gatherTR, `F0.V11.interp_lazy,
  `F0.V11.compact_eq_compactFast, `F0.V11.elaborator_lazy]

/-- Like SpecFreeze.audit, start with library constants only. No theorem
in the candidate can justify a declaration already in this environment. -/
private def audit (trusted : Kernel.Environment) (env : Environment)
    (names : Array Name) : IO Unit := do
  let mut additions : Std.HashMap Name ConstantInfo := {}
  for n in names do
    let c ← declaration env n
    if let some original := trusted.find? n then
      unless original == c do throw <| IO.userError s!"conflicting library declaration {n}"
    else
      if c.isAxiom || c.isPartial || c.isUnsafe || (c matches .opaqueInfo _) then
        throw <| IO.userError s!"cannot replay {n}"
      additions := additions.insert n c
  let checked ← trusted.replay additions
  for (n, _) in additions do
    unless (checked.find? n).isSome do throw <| IO.userError s!"missing replayed declaration {n}"
  IO.println s!"REPLAY targeted {additions.size} additions"

/-- Reject meta imports before any project elaboration. Inspect the compiled
import graph independently in projectIssues. The only external dependency
of the proof sources is the pinned Init. -/
def headers (src : System.FilePath) (mods : List Name) : IO Unit := do
  for m in mods do
    if [`Init, `Std, `Lean].any (·.isPrefixOf m) then
      throw <| IO.userError s!"reserved project module {m}"
    let file := modToFilePath src m "lean"
    let (deps, _, messages) ← Elab.parseImports (← IO.FS.readFile file) (some file.toString)
    if messages.hasErrors then throw <| IO.userError s!"invalid header in {m}"
    for dep in deps do
      unless dep.module == `Init || mods.contains dep.module do
        throw <| IO.userError s!"prohibited header import {m} -> {dep.module}"
  IO.println s!"HEADERS {mods.length} project modules plus Init"

private def extract (layout : Layout) (out : System.FilePath) : IO Unit := do
  searchPathRef.set [layout.stdlib]
  let trusted ← importModules #[{module := `Init}] {} (loadExts := false) (level := .private)
  searchPathRef.set [layout.lib, layout.stdlib]
  let env ← readProject layout (roots.map Prod.fst).eraseDups
  for (m, n) in roots do
    discard <| checkRoot env m n
    IO.println s!"ROOT {m} {n}"
  let subs ← replacements env layout.project
  unless (subs.map privateToUserName).qsort Name.lt == expectedCSimp.qsort Name.lt do
    throw <| IO.userError "unexpected project csimp inventory"
  let deps ← closure env (roots.map Prod.snd) false
  let proof ← closure env (roots.map Prod.snd ++ subs.toList) true
  let (issues, indices) ← projectIssues env layout.project
  for issue in issues do IO.println s!"FORBIDDEN {issue}"
  if let some issue := issues[0]? then throw <| IO.userError issue
  for t in [deps, proof] do
    if let some (_, reason) := t.violations[0]? then throw <| IO.userError reason
  audit trusted.toKernelEnv env proof.names
  IO.println s!"INDEX reconstructed={indices.size} substitutions={subs.size}"
  IO.FS.withFile (out / "proof-dependencies") .write fun h => do
    for n in proof.names do h.putStrLn (Json.arr #[name (← owner env n), name n]).compress
  IO.FS.withFile (out / "records") .write fun h => do
    h.putStrLn versionString
    for m in env.header.moduleNames, data in env.header.moduleData do
      let axs := data.constants.filterMap fun c => if c.isAxiom then some c.name else none
      h.putStrLn (moduleRow m data.isModule data.imports axs).compress
    for n in deps.names do
      h.putStrLn (declarationRow (← owner env n) (← declaration env n)).compress
  let rows := roots.map fun (m, n) => Json.mkObj [("module", name m), ("theorem", name n)]
  IO.FS.writeFile (out / "inventory") (Json.mkObj [("version", toJson 1), ("roots", toJson rows)]).compress
  IO.println s!"EXTRACT modules={env.header.moduleNames.size} statements={deps.names.size} proof={proof.names.size}"

end ExportRoots

def main (args : List String) : IO Unit := do
  if let ["--headers", src, order] := args then
    let mods := (← IO.FS.lines order).toList.map fun s => (s.replace "/" ".").toName
    return ← ExportRoots.headers src mods
  let [stdlib, lib, order, out] := args | throw <| IO.userError "expected stdlib, objects, order, output"
  let mods := (← IO.FS.lines order).toList.map fun s => (s.replace "/" ".").toName
  unless !mods.isEmpty && mods == mods.eraseDups do throw <| IO.userError "missing or duplicate module"
  ExportRoots.extract ⟨lib, stdlib, .ofList mods⟩ out
