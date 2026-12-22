import LedgerControls
import Lean.Elab.Command
import Lean.Util.CollectAxioms

open Lean in
run_cmd do
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  for root in [``Ledger.establish, ``Ledger.fromRead, ``Ledger.small_safe,
      ``Ledger.million_safe, ``Ledger.lost_control, ``Ledger.overflow_control,
      ``Ledger.weak_control] do
    let axioms ← collectAxioms root
    logInfo m!"{root}: {axioms}"
    for ax in axioms do
      unless allowed.contains ax do
        throwError "{root} depends on unexpected axiom {ax}"
