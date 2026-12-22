import StockControls
import Lean.Elab.Command
import Lean.Util.CollectAxioms

open Lean in
run_cmd do
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  for root in [``Stock.source_gap, ``Stock.unavailable, ``Stock.isolated, ``Stock.check,
      ``Stock.obligations, ``Stock.invalid_control, ``Stock.overflow_control, ``Stock.weak_control] do
    let axioms ← collectAxioms root
    logInfo m!"{root}: {axioms}"
    for ax in axioms do
      unless allowed.contains ax do
        throwError "{root} depends on unexpected axiom {ax}"
