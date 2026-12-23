import ModelControls
import ModelTargets
import B0V1Inventory
import Lean.Util.CollectAxioms

open Lean F0.Models F0.Models.Tests F0.Models.Targets F0029.B0.V1.Inventory in
run_cmd do
  let env ← getEnv
  for root in [``F0.Models.compose, ``F0.Models.resolve, ``Resolved.ready, ``writer_wins,
      ``cycle, ``unknown, ``duplicate, ``unknownBinding, ``wrongType, ``missing, ``fixed,
      ``inherited, ``replaced, ``initialized, ``overrideDefault, ``cleared, ``provenance,
      ``declarationOrigin, ``unknownSetting, ``newSpec, ``stock, ``capacity, ``idioms, ``emptyLists] do
    let axioms ← collectAxioms root
    logInfo m!"{root}: {axioms}"
    for ax in axioms do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"
    if let some (.thmInfo _) := env.find? root then
      requireClean root root.toString
    else
      let nodes ← constants env root
      let edges ← imports env root
      for n in nodes.toList do
        if legacy n || legacy (← owner env n) then throwError "legacy constant {n}"
      if edges.any (legacy ·.1) then throwError "legacy import"
      logInfo m!"{root}: {nodes.toList.length} constants (0 banned), {edges.size} imports (0 banned)"
