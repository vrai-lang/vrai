import StockEndpoints
import Lean.Elab.Command
import Lean.Util.CollectAxioms

open Lean Stock.Family in
run_cmd do
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  for root in [``concrete, ``annotation, ``framing, ``in_range, ``binding, ``extracted, ``bridge,
      ``obligations, ``steps, ``mem_dedup, ``follows, ``evidence, ``conservation, ``replay,
      ``lost_credit, ``endpoints, ``bounds, ``zero, ``credited_rejects, ``concrete_trace] do
    let axioms ← collectAxioms root
    logInfo m!"{root}: {axioms}"
    for ax in axioms do
      unless allowed.contains ax do
        throwError "{root} depends on unexpected axiom {ax}"
