# Stock ledger, isolated inductive reader (#557)

The [RFC](../../../../docs/research/inductive-model-entry.md) keeps metadata
outside signed B0. The `stock-ledger` recipe takes the same fresh output
directory, lane guard, Lean binary and AST dumper as `conservation`. It exports
the unchanged `spock/examples/stock_ledger.spock` from the repository root.
The parser export remains an input to Lean.

## Two statements about conserved

* `Stock.source_gap` and `Stock.unavailable` preserve the CP2 refusal.
  `SourceSem.load` rejects the setting at line 39 before initialization.
  `SourceSem.Safe` requires a ready load. A gap supplies no violation.
* `Stock.view_safe` proves `InductiveFrame.ViewSafe` for that original graph
  and `conserved`. This requires a successful metadata read and ordinary
  safety of the graph with the one validated setting removed. No production
  checker consumes this theorem. Original-graph issuance remains blocked.

`SemFrameInductive` retains ordered references, spans and the original entry
index. `single_deletion` and `source_site` link the index to the sole setting.
`ReaderControls.stock_projection` checks the entire resulting graph against
an independent filter, including all other entries and the sibling model.
`unchanged` proves identity without metadata. `admitted` shows that the
old entry check implies identical load results and equivalent safety.

The reader accepts nonempty sequences of distinct, unambiguous inherent
`fn(self) -> Bool` references on the selected two-integer state. The pilot
uses a checked sum equality followed optionally by paired lower bounds.
Unsupported bodies or program shapes yield no proof. The candidate never
filters starts or steps and never changes the requested predicates.

`Stock.obligations` checks all eight ledger obligations and the ordered
source evaluations for arbitrary rows. `Stock.declared_truth` proves that
on valid rows the strengthening holds exactly when both declared predicates
evaluate successfully to true. The existing symbolic step bridge covers
the action calls and local credit binding.

## Checked replay for lost_unit

`InheritedFrame` accepts one uniquely resolved parent and literal Bool or
checked Int overrides of existing bindings. Each override replaces its parent
slot, matching the bounded case of the [Rust resolver](../../../../spock/crates/spock_types/src/lower.rs#L943-L979).
The child may also carry one opaque `expect` setting. Other child entries,
ambiguous or cyclic inheritance, deeper chains and invalid overrides are
refused. The inherited strengthening passes through the same metadata reader.
No assumption of inductiveness is needed to check a violation.

`Stock.LostUnit.lost_unit` proves `ViewViolation` on the unchanged export.
It connects the projection to `SourceSem.checkViolation_sound` on the
operational graph. The supplied witness reserves one unit, then cancels
without credit, moving from (2, 0) through (1, 1) to (1, 0). Replay checks
both edges, the clean prefix and the first failure. Slot 0 is conservation.
The capacity predicate still holds. `replay_independent` proves the same
violation with the expectation removed or replaced by any expression.
The original loader still refuses the model base.

`LostControls` tests six inheritance errors, seven binding and metadata errors,
a skipped step and a wrong slot. With a true override the witness fails and
the proof for conserved also establishes safety of the projected child.

## Controls and isolation

`ReaderControls` mutates the quoted AST to exercise malformed entries,
duplicates, resolution, signatures and unsupported expressions. The recipe
also exports three source mutations.

* Negative stock stops at assumption 0.
* Adding the largest signed 64-bit integer to held on cancel fails definedness.
  Checked replay reaches a step fault at (1, 1) from (2, 0) on the operational graph.
* Conservation alone is closed but admits (-1, 3), which violates capacity.
  This witness refutes implication without asserting reachability.

`StockAudit` checks theorem dependencies. Recheck both signed packets with
the [D1 unit and audit recipes](../../b0dep/b0-v1-source/README.md).
The certification driver would need separate admission and trust review before
using this proof strategy.
