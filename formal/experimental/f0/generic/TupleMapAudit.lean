import TupleMapProbe
import Lean.Elab.Command
import Lean.Util.CollectAxioms

open Lean TupleProof.FiniteMap in
run_cmd do
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  for root in [``initial_sound, ``columns, ``get_put, ``preserve, ``finish_ok, ``lookup_total,
      ``Store.sound, ``Probe.init, ``Probe.prepare_bridge, ``Probe.prepare_sound,
      ``Probe.invalid, ``Probe.broken_update, ``Probe.inconsistent, ``Probe.boundary] do
    let axioms ← collectAxioms root
    logInfo m!"{root}: {axioms}"
    for ax in axioms do
      unless allowed.contains ax do
        throwError "{root} depends on unexpected axiom {ax}"
