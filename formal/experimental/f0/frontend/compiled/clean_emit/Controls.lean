import Emit

open Lean CleanEmit ExportRoots

-- Copy a real generator result under a fresh auxiliary name in Candidate.
-- A changed body and a standalone project tag must fail independently.
private def sparseControl (lib env : Environment) (label : String) : IO Unit := do
  let fresh ← replay lib env (.ofList [`Candidate])
  let n := `target._sparseCasesOn_1
  let expected := match label with
    | "SparseBody" => s!"sparse {n}: different body"
    | "SparseTag" => s!"standalone project mark {n}"
    | _ => ""
  let mut reason := ""
  try
    let rebuilt ← sparseEliminators fresh env lib #[n]
    unless isSparseCasesOn rebuilt n do throw <| IO.userError "no fresh tag"
  catch e => reason := e.toString
  unless expected == reason do throw <| IO.userError s!"{label} expected '{expected}' got '{reason}'"
  IO.println s!"PASS {label} {reason}"

private def expectRefusal (expected : String) (action : IO α) : IO Unit := do
  let mut reason := ""
  try
    discard action
  catch e => reason := e.toString
  unless reason == expected do
    throw <| IO.userError s!"expected '{expected}' got '{reason}'"
  IO.println s!"REFUSED {reason}"

private def testRules (source fresh : Environment) : IO Environment := do
  let good : Replacement := ⟨`idNat, `goodEq, `otherNat, `Candidate, "positive control"⟩
  for (eqn, why) in [(`wrong, "wrong left side"), (`conditionalEq, "conditional equation"),
      (`polyEq, "universes"), (`aliasEq, "wrong type"), (`selfEq, "self replacement"),
      (`missingEq, "missing equation")] do
    expectRefusal s!"{why} {eqn}" (checkReplacement source fresh {good with equation := eqn})
  expectRefusal "universes swappedEq"
    (checkReplacement source fresh ⟨`polyTwo, `swappedEq, `otherTwo, `Candidate, "swapped levels"⟩)
  expectRefusal "unexpected right side goodEq"
    (checkReplacement source fresh {good with expectedRhs := `thirdNat})
  expectRefusal "wrong origin idNat, expected Other"
    (checkReplacement source fresh {good with origin := `Other})
  unless (← ExportRoots.replacements source (.ofList [`Candidate])).isEmpty do
    throw <| IO.userError "positive equality carries a csimp attribute"
  let rhs ← checkReplacement source fresh good
  let clean ← fromEquation fresh good.original good.equation
  unless (clean.find? (Compiler.mkUnsafeRecName good.original)).bind (·.value?) == some (mkConst rhs) do
    throw <| IO.userError "replacement body was not installed"
  return clean

private def fixture (lib env : Environment) (label : String) (project : NameSet) : IO Unit := do
  if label == "Support" then
    let fresh ← replay lib env project
    let proof ← closure fresh [`check] true
    expectRefusal "unexpected opaque dependency Surface.decodeArg" (excludeProofSupport proof)
    expectRefusal "checker reached support Surface.decodeArg" (excludeRuntimeSupport fresh lib `check)
    return
  if label == "Collision" then
    let fresh ← replay lib env project
    expectRefusal "wrong origin check.cleanEquation, expected Equations" (fromUnfolding env fresh `check)
    expectRefusal "self loop check.cleanEquation" (fromEquation fresh `check `check.cleanEquation)
    return
  let mut reason := ""
  try
    guardModules env project
    let (issues, _) ← projectIssues env project
    if let some e := issues[0]? then throw <| IO.userError e
  catch e => reason := e.toString
  let expected := match label with
    | "Bad" => "Candidate fake_eq uses sorryAx"
    | "Impl" => "project implemented_by idNat in Candidate"
    | "Unsafe" => "project unsafe other in Candidate"
    | "Partial" => "project opaque other in Candidate"
    | "Extern" => "project extern idNat in Candidate"
    | "Pass" => "Candidate compiler pass myPass"
    | "Axiom" => "Candidate axiom unrelated"
    | _ => ""
  unless expected == reason do throw <| IO.userError s!"{label} expected '{expected}' got '{reason}'"
  if !reason.isEmpty then IO.println s!"REFUSED {label} {reason}"
  if label.startsWith "Sparse" then return ← sparseControl lib env label
  if ["Pass", "Extern", "Unsafe", "Partial"].contains label then return
  -- Only the negative fixtures proceed after a guard rejection. Use exactly
  -- the production replay and emission path to test independent isolation.
  let mut fresh ← replay lib env project
  if label == "Bad" || label == "Axiom" then
    let ax := if label == "Bad" then "sorryAx" else "unrelated"
    let bad : Replacement := ⟨`idNat, `fake_eq, `alwaysZero, `Candidate, "negative control"⟩
    expectRefusal s!"unaccounted axiom {ax}" (checkReplacement env fresh bad)
    expectRefusal s!"unaccounted axiom {ax}" (fromEquation fresh `idNat `fake_eq)
  if label == "Rules" then fresh ← testRules env fresh
  if label == "Swap" || label == "Axiom" then
    let thm := if label == "Swap" then `swap else `fake_eq
    unless (← ExportRoots.replacements env project) == #[thm] do
      throw <| IO.userError "missing global csimp"
  if fresh.contains `idNat then
    let (target, _) ← runCore fresh (Compiler.CSimp.replaceConstant fresh (mkConst `idNat))
    unless target == mkConst `idNat && (Compiler.getImplementedBy? fresh `idNat).isNone do
      throw <| IO.userError "project substitution survived replay"
  for n in [`alwaysZero, `otherNat] do
    if fresh.contains n then fresh ← compile fresh #[n]
  if label == "Equation" then
    fresh ← fromUnfolding env fresh `check
  if label == "Rec" || label == "Equation" then
    for n in [`check.match_1, `check._f] do
      if fresh.contains n && (label == "Rec" || n != `check._f) then
        IO.println s!"compiling {n}"
        fresh ← compile fresh #[n]
  if label != "Missing" && fresh.contains `idNat then fresh ← compile fresh #[`idNat]
  fresh ← compile fresh #[`check]
  fresh ← compile fresh #[`main]
  emit fresh "Clean.c"
  writeSymbols fresh "Clean.symbols.tsv" false

-- Inspect the old environment for diagnostics only. Never transfer a tag.
private def inventory (env fresh lib : Environment) (project : NameSet) : IO Unit := do
  let groups ← reachable fresh lib [`F0.V11.Compiled.checkBytes]
  let mut matchers : NameSet := {}
  let mut instances : NameSet := {}
  for m in env.header.moduleNames, i in [:env.header.moduleNames.size] do
    unless project.contains m do continue
    for e in Meta.Match.Extension.extension.getModuleEntries env i do
      matchers := matchers.insert e.name
    for e in Meta.instanceExtension.ext.getModuleEntries env i do
      let val := match e with | .global v | .scoped _ v => v
      if let some n := val.globalName? then instances := instances.insert n
  let mut visited : NameSet := {}
  for ns in groups do
    for n in ns do
      let some (.defnInfo d) := fresh.find? n | throw <| IO.userError s!"not definition {n}"
      let v := ((fresh.find? (Compiler.mkUnsafeRecName n)).bind fun ci => ci.value?).getD d.value
      let refs := v.getUsedConstantsAsSet.toList
      for k in refs do
        if !lib.contains k && isCasesOnRecursor fresh k then visited := visited.insert k
      let kind :=
        if isCasesOnRecursor env n then "casesOn"
        else if (Meta.getSparseCasesOnInfoCore env n).isSome then "sparse"
        else if isSparseCasesOn env n then "ctorElim"
        else if isNoConfusion env n then "noConfusion"
        else if isRecOnRecursor env n then "recOn"
        else if isBRecOnRecursor env n then "brecOn"
        else if isAuxRecursor env n then "auxRec"
        else if (isCtorIdxCore? env n).isSome then "ctorIdx"
        else if env.isProjectionFn n then "projection"
        else if Meta.isMatcherLikeCore env n then "matcherLike"
        else if matchers.contains n then "matcher"
        else if instances.contains n then "instance"
        else if fresh.contains (Compiler.mkUnsafeRecName n) then "equation"
        else "ordinary"
      let recs := refs.filter fun k => fresh.find? k matches some (.recInfo _)
      IO.println s!"INV {kind} {n} raw={recs} sparseTag={isSparseCasesOn env n}"
  IO.println s!"INVENTORY groups={groups.length} definitions={groups.flatten.length} ordinaryCasesOn={visited.size}"

private def real (label : String) (lib : Environment) (dir stdlib : System.FilePath) : IO Unit := do
  let order ← IO.FS.lines (dir / "order")
  let project := NameSet.ofList (`Equations :: (order.toList.map fun s => (s.replace "/" ".").toName))
  let native := label == "native" || label == "forged"
  let extra ← if native then IO.FS.lines (dir / "native") else pure #[]
  let allModules := project ++ NameSet.ofList (extra.toList.map fun s => (s.replace "/" ".").toName)
  searchPathRef.set [dir / "lib", stdlib]
  let env ← readModule ⟨dir / "lib", stdlib, allModules⟩ `Equations
  guardModules env allModules
  let checked := if native then allModules.filter (fun m => m != `Surface.Json) else allModules
  let (issues, idx) ← projectIssues env checked
  if let some e := issues[0]? then throw <| IO.userError e
  let render := mkPrivateNameCore `ModelCompose `F0.Models.render
  let check := `F0.V11.Compiled.checkBytes
  let filtered := `F0.V11.Compiled.checkFilteredBytes
  let direct := label == "direct"
  let interp := `F0.V11.interp
  let proofRoots := if direct then [interp] else if label == "render" then [render] else
    [`F0.V11.Compiled.checkBytes_sound, check]
  -- Audit the two routes independently so a shared failure names both paths.
  let plainProof ← closure env proofRoots true true
  let filteredProof ← if direct || label == "render" then pure plainProof
    else closure env [`F0.V11.Compiled.checkFilteredBytes_sound, filtered] true true
  IO.println s!"ignored {idx.size} implementations, no project extensions loaded"
  if native then
    auditSupport env plainProof
    excludeProofSupport filteredProof
  if let some e := plainProof.failure <|> filteredProof.failure then throw <| IO.userError e
  let mut fresh ← replay lib env allModules
  let mut inds := #[]
  let mut recs := #[]
  for m in env.header.moduleNames, data in env.header.moduleData do
    unless allModules.contains m do continue
    for c in data.constants do
      if c matches .inductInfo _ then inds := inds.push c.name
      if let some n := Compiler.isUnsafeRecName? c.name then
        if fresh.contains n && !trustedNames.contains n then recs := recs.push n
  -- Only the full checker uses the release policy. Keep the original direct
  -- probe and the pre-reconstruction inventory independent of substitutions.
  let rules := if native || label == "real" then replacementsForEmission else []
  let mut aliases : NameSet := {}
  let mut targets : NameSet := {}
  for rule in rules do
    let rhs ← checkReplacement env fresh rule
    if aliases.contains rule.original || targets.contains rule.original || aliases.contains rhs then
      throw <| IO.userError s!"duplicate or chained replacement {rule.original}"
    aliases := aliases.insert rule.original
    targets := targets.insert rhs
  for n in recs do
    if aliases.contains n then continue
    if direct && n == interp then
      let some (.defnInfo d) := fresh.find? n | throw <| IO.userError s!"missing {n}"
      IO.println s!"DIRECT {n} {d.value.getUsedConstantsAsSet.toList}"
      continue
    fresh ← fromUnfolding env fresh n
    IO.println s!"EQUATION {n}"
  for rhs in targets.toList do
    unless fresh.contains (Compiler.mkUnsafeRecName rhs) do
      throw <| IO.userError s!"missing checked RHS equation {rhs}"
  for rule in rules do
    fresh ← fromEquation fresh rule.original rule.equation
  if native then fresh ← installSupport fresh env
  fresh ← eliminators fresh inds
  fresh ← compile fresh inds
  if label == "inventory" then return ← inventory env fresh lib project
  let roots := if direct then [interp] else if native then [`main] else if label == "render" then [render] else
    [render, `F0.V11.Compiled.Wire.number, check, filtered]
  if native then
    excludeRuntimeSupport fresh lib check
    excludeRuntimeSupport fresh lib filtered
  for root in roots do
    let runtime := (← reachable fresh lib [root]).flatten.toArray
    if root == check || root == filtered || native then
      for rhs in targets.toList do
        unless runtime.contains rhs do throw <| IO.userError s!"unreachable approved RHS {rhs}"
    if native then
      for n in [check, filtered] do
        unless runtime.contains n do throw <| IO.userError s!"missing checker {n}"
      IO.println s!"RUNTIME SUPPORT {trustedNames.filter runtime.contains}"
    let clean ← sparseEliminators fresh env lib runtime
    let groups ← reachable clean lib [root]
    IO.println s!"ROOT {root} groups={groups.length}"
    (← IO.getStdout).flush
    let mut work := clean
    for ns in groups do
      try
        work ← compile work ns.toArray
      catch e => throw <| IO.userError s!"at {ns}: {e}"
    emit work (dir / s!"{root}.c")
    writeSymbols work (dir / s!"{root}.symbols.tsv") native
    IO.println s!"EMITTED {root} bytes={(← IO.FS.readBinFile (dir / s!"{root}.c")).size}"

unsafe def main (args : List String) : IO Unit := do
  let [dir, stdlib, label] := args | throw <| IO.userError "arguments"
  let native := label == "native" || label == "forged"
  let lib ← trusted stdlib native
  if native || ["real", "inventory", "render", "direct"].contains label then return ← real label lib dir stdlib
  searchPathRef.set [dir, stdlib]
  if ["Support24", "Support25", "Support26"].contains label then
    let env ← readModule ⟨dir, stdlib, .ofList [`Surface.Json, `NativeMain]⟩ `NativeMain
    let proof ← closure env [`check] true
    if let some e := proof.failure then throw <| IO.userError e
    if label == "Support25" then
      auditSupport env proof
      IO.println "PASS 25 native declarations"
    else
      let count := if label == "Support24" then 24 else 26
      expectRefusal s!"expected 25 native declarations, got {count}" (auditSupport env proof)
    return
  let root := if label == "Equation" then `Equations else `Candidate
  let project := NameSet.ofList [`Candidate, root]
  let env ← readModule ⟨dir, stdlib, project⟩ root
  fixture lib env label project
