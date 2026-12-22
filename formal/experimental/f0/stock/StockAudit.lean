import StockControls
import ReaderControls
import LostControls
import Lean.Elab.Command
import Lean.Util.CollectAxioms

open Lean in
run_cmd do
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  for root in [``InheritedFrame.replay_sound, ``Stock.LostUnit.source_gap,
      ``Stock.LostUnit.source_steps, ``Stock.LostUnit.lost_unit, ``Stock.LostUnit.independent,
      ``Stock.LostUnit.replay_independent, ``Stock.LostUnit.inheritance_controls,
      ``Stock.LostUnit.override_controls, ``Stock.LostUnit.repaired_safe,
      ``Stock.LostUnit.witness_controls, ``InductiveFrame.single_deletion, ``InductiveFrame.source_site,
      ``InductiveFrame.unchanged, ``InductiveFrame.admitted, ``Stock.ReaderControls.syntax_controls,
      ``Stock.ReaderControls.resolution_controls, ``Stock.ReaderControls.stock_projection,
      ``Stock.ReaderControls.compatibility, ``Stock.declared_truth, ``Stock.view_safe,
      ``Stock.source_gap, ``Stock.unavailable, ``Stock.isolated, ``Stock.check,
      ``Stock.obligations, ``Stock.invalid_control, ``Stock.overflow_control, ``Stock.weak_control] do
    let axioms ← collectAxioms root
    logInfo m!"{root}: {axioms}"
    for ax in axioms do
      unless allowed.contains ax do
        throwError "{root} depends on unexpected axiom {ax}"
