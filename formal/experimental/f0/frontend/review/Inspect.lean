import SourceFamily
import B0V1Inventory
import Lean.Util.CollectAxioms

open Lean F0029.B0.V1.Inventory

private def approved (allowed : List String) (m : Name) : Bool :=
  [`Init,`Std,`Lean].any (·.isPrefixOf m) || allowed.contains m.toString

-- Test the exact six-argument application. No unfolding of wrappers,
-- implication stripping, or definitional equality at this policy boundary.
private def shape (e : Expr) : Bool :=
  e.isAppOfArity ``SourceDraft.Claim 6 &&
    e.getAppArgs[3]!.isAppOfArity ``List.nil 1

private def pendingOnly (env : Environment) (pending : List Name) : Bool :=
  !pending.isEmpty && pending.all (!env.contains ·)

run_cmd do
  let env ← getEnv
  unless pendingOnly env [`SourceDraft.verified] && !pendingOnly env [] &&
      !pendingOnly env [``SourceDraft.fromCanonical] do
    throwError "empty review queue or premature headline"
  let allowed := (← IO.FS.lines "statement.modules").toList
  let claim := ``SourceDraft.Claim
  let mut report := #[]
  for root in [claim, ``SourceDraft.byInduction, ``SourceDraft.byClosure,
      ``SourceDraft.byViolation, ``SourceDraft.fromCanonical,
      ``SourceDraft.recover_full, ``SourceDraft.refuse_constraints] do
    let some info := env.find? root | throwError "missing {root}"
    if [``SourceDraft.byInduction, ``SourceDraft.byClosure, ``SourceDraft.byViolation,
        ``SourceDraft.fromCanonical].contains root then
      -- These are generic lemmas, never closed headlines.
      let target := info.type.getForallBody
      let some proof := env.find? ``F0.Canonical.finiteSafe | throwError "missing control"
      unless shape target && !shape (.forallE .anonymous proof.type target .default) do
        throwError "conditional or wrong schema {root}"
    let axs ← collectAxioms root
    unless axs.all (fun n => [``propext,``Classical.choice,``Quot.sound].contains n) do
      throwError "axioms {root} {axs}"
    let used ← constants env root
    let edges ← imports env root
    for n in [claim, ``F0.Canonical.read, ``F0.Loading.loadPlanWith,
        ``SourceSem.checkAssumptions, ``F0.Canonical.Reached,
        ``F0.Canonical.Context.diagnostic, ``F0.Canonical.Context.path,
        ``F0.Canonical.Context.edges, ``F0.Canonical.Eval.stepWith, ``F0.Canonical.Eval.diagnostic] do
      unless used.contains n do throwError "missing {n} in {root}"
    for n in [``SourceSem.load,``F0.loaded,``SemSystemV2.lower,``SourceSem.reach,
        ``SourceSem.search,``SourceSem.explore,``SourceSem.findTrace,
        ``SourceDraft.SafeC,``SourceDraft.Verdict] do
      if used.contains n then throwError "unexpected {n} in {root}"
    for n in used.toList do
      let m ← owner env n
      if legacy n || legacy m || (root == claim && !approved allowed m) then
        throwError "forbidden {n} in {m}"
    for (m,_) in edges do
      if legacy m || (root == claim && !approved allowed m) then
        throwError "forbidden import {m}"
    if root == claim then
      unless allowed.all (fun s => edges.any (fun e => e.1.toString == s)) &&
          !approved allowed (← owner env ``F0.Canonical.finiteSafe) do
        throwError "stale or proof-side statement allowlist"
    logInfo m!"{root} constants={used.toList.length} imports={edges.size} legacy=0/0 axioms={axs}"
    report := report.push (root.toString,used.toList.length,edges.size,axs.map Name.toString)
  IO.FS.writeFile "roots.json" (toJson report).compress
