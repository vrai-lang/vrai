# Stock ledger, CP2 source loading boundary (#557)

The `stock-ledger` recipe takes the same fresh output directory, lane guard,
Lean binary and AST dumper as `conservation`. It exports the unchanged
`spock/examples/stock_ledger.spock` from the repository root. The parser
export remains an input to Lean.

`Stock.source_gap` reproduces the refusal for `conserved`. The model sets
`inductive` at line 39. `SemFrame.entriesRead` rejects that key before
initialization. `SemSystem.Safe` requires a ready load, so the gap rules out
issuing safety and supplies no violation. The shared loader would need a
defined treatment of this entry before the certification driver could
consume a proof on the original graph.

## Diagnostic only

`Stock.isolated` checks that removing just that setting from the selected
model makes loading succeed. `Stock.obligations` reads the candidate methods
from the original annotation and uses their bodies to derive the sum and
lower bounds. It checks the projected graph's loaded start, ordered requests
and simultaneous updates for every row using the existing ledger bridge.
The shared evaluator handles constants, assumptions, action calls and
the local credit binding. All eight induction obligations concern this
diagnostic input. There is no transfer theorem to the original graph.

The recipe exports three mutations separately. Each control uses the same
diagnostic projection.

* Negative stock stops at assumption 0.
* Adding the largest signed 64-bit integer to held on cancel fails definedness.
  Checked replay reaches a step fault at (1, 1) from (2, 0).
* Conservation alone is closed but admits (-1, 3), which violates capacity.
  This witness refutes implication without asserting reachability.

Inheritance, overrides and replay of `lost_unit` remain beyond the CP2 stop.
