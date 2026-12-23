import SourceStatementV11
import B0V1Inventory
import Lean.Util.CollectAxioms

/-! The part of the packet that needs the compiled declarations. It reads `profile.conf` and
`statement.modules`, refuses what they do not allow, and writes what a reviewer compares:

* `modules.json`: which modules the statement imports, from the compiled files.
* `roots.json`: what each root itself depends on, which is less than its module imports.
* `types.json`: the type of every public declaration. -/

open Lean Elab Command F0029.B0.V1.Inventory

private def values (key : String) : IO (List Name) := do
  return (← IO.FS.lines "profile.conf").toList.filterMap fun line =>
    match line.splitOn " " with
    | [k, v] => if k == key then some v.toName else none
    | _ => none

private def library (m : Name) : Bool := [`Init,`Std,`Lean].any (·.isPrefixOf m)

/-- Every argument is shown, so two types that print alike are alike. -/
private def printed (type : Expr) : CommandElabM String :=
  liftCoreM <| withOptions (fun o => o |>.set `pp.explicit true |>.set `pp.universes true
      |>.set `pp.notation false |>.set `pp.fullNames true |>.set `pp.deepTerms true
      |>.set `pp.proofs true |>.set `pp.maxSteps 1000000) do
    return (← (Meta.ppExpr type).run').pretty 1000000

run_cmd do
  let env ← getEnv
  let queue ← values "headline"
  if queue.isEmpty then throwError "empty review queue"
  for n in queue do
    if env.contains n then throwError "premature headline {n}"
  -- A blocked module is in the closure but may not carry any of the meaning.
  let approved := (← IO.FS.lines "statement.modules").toList.filterMap fun line =>
    match line.splitOn "\t" with
    | [m, group] => if group == "blocked" then none else some m.toName
    | _ => none
  let means := fun m => library m || approved.contains m
  let roots ← values "root"
  let needs ← values "need"
  let evidence ← values "evidence"
  let some claim := roots.head? | throwError "no roots"
  unless claim == ``SourceStatementV11.Claim do throwError "the first root is not the claim"
  let mut report : Array (String × Json) := #[]
  for root in roots do
    let some info := env.find? root | throwError "missing root {root}"
    let axs := (← collectAxioms root).qsort Name.lt
    for ax in axs do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax} under {root}"
    -- A statement may not take a certificate as a premise, wherever the certificate is defined.
    for n in info.type.getUsedConstants do
      unless means (← owner env n) && !evidence.any (·.isPrefixOf n) do
        throwError "proof-side premise {n} of {root}"
    let used ← constants env root
    for n in needs do
      unless used.contains n do throwError "{root} does not use {n}"
    let mut homes : NameSet := {}
    for n in used.toList do
      let m ← owner env n
      if legacy n || legacy m then throwError "legacy {n} under {root}"
      -- The claim is a definition, so all that it reaches is meaning.
      if root == claim && (!means m || evidence.any (·.isPrefixOf n)) then
        throwError "proof-side meaning {n} of {root}"
      unless library m do homes := homes.insert m
    report := report.push (root.toString, .mkObj [("axioms", toJson (axs.map Name.toString)),
      ("constants", toJson used.toList.length), ("modules", toJson (homes.toList.map Name.toString))])
  IO.FS.writeFile "roots.json" (Json.mkObj report.toList).compress
  let modules := (← imports env claim).filter (!library ·.1)
  IO.FS.writeFile "modules.json" (Json.mkObj (modules.toList.map fun (m, deps) =>
    (m.toString, toJson ((deps.filter (!library ·)).map Name.toString)))).compress
  let mut types : Array (String × Json) := #[]
  for n in roots ++ (← values "public") do
    let some info := env.find? n | throwError "missing declaration {n}"
    types := types.push (n.toString, toJson (← printed info.type))
  IO.FS.writeFile "types.json" (Json.mkObj types.toList).compress
