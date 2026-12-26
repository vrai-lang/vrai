# Automatic branching experiment

Use `just automatic` with the [same arguments as `just prove`](README.md#checking-a-request).
Only the entry source, its imports and the model selection describe the
question. The other arguments point to tools and fresh output directories.
This is a candidate for the experimental f0 source driver. It does not change
the installed command, limits, claims, judges, ledger or automatic totals.
The new fair reachability statement and all proof routes await approval.

[SelectProbe.lean](SelectProbe.lean) reads the question and tries the same
checks in the same order on every input. It can select a strategy or decline
the request. Selection supplies no proof. [The runner](automatic.py) replays
the selected check and requires identical source exports. A changed export,
failed build, timeout or failed proof audit stops the run without a verdict.

* `true` and `false` are per occurrence in source order. Inspect
  `request/proof/Result.lean` for the bound question and
  `request/proof/Audit.log` for the axiom and dependency audit.
* `unsupported` means the readers did not admit a full batch.
  `open` means no strategy proved the batch. Neither means false.
  In particular, a supported branching property beside a different kind of
  request cannot produce a verdict for the combined model.
* This experiment materializes starts, can use the domain of an individual
  field and can traverse witness prefixes. Safety and predicate totality use
  induction over symbolic records. There is no visited set or list of
  reachable states to replay. The source exporter and correspondence to
  Spock remain outside Lean. No part of a proof is written for a single model.

## Branching cohort

The [December inventory](../../../../../../docs/research/2026-12-25-language-gaps.md)
predates the finite branching reader. Spock visits three to five states in
each of these models. The finite reader already handles the ordinary
questions. Only the two fair questions needed a new statement.

| Source and model | Answers | Check |
| --- | --- | --- |
| `fair_recovery::ordinary` | true | [Local choice](CHOICES.md) |
| `fair_recovery::fair` | true | [Fair continuation](README.md) |
| `fair_recovery::unfair_parking` | false | [Fairness obstruction](README.md) |
| `recovery_routes::every_site_recoverable` | true | [Local choice](CHOICES.md) |
| `recovery_routes::can_wait_forever` | true | [Progress](PROGRESS.md) |
| `recovery_routes::recovery_not_inevitable` | false | [Progress](PROGRESS.md) |
| `recovery_choices::recoverable` | true, true | [Independent choices](CHOICES.md) |
| `recovery_choices::no_rollback` | false, true | [Exclusion and local choice](CHOICES.md#when-a-choice-is-impossible) |
| `recovery_choices::may_retry_forever` | false | [Progress](PROGRESS.md) |
| `reset_cause::same_open_reader` | true | [Checked exits](BOUNDARY.md) |
| `snapshot_order::both_orders_reachable` | true | [Bounded paths and step checks](ORDERS.md) |

Spock stops at the failure of `both_exits` in `no_rollback` and explicitly
leaves `can_settle_in_one` unchecked. Lean checks that second answer independently.

## Imported definitions

The [existing module reader](../README.md#what-is-missing) can reject an
entire source because it names a branching operator. When that linker
refuses, [BranchImports](BranchImports.lean) tries the same v1.1 scopes,
declaration names and expression walk with the operators and `within`
available in parameterless temporal definitions. This restricted path
accepts functions, structs, implementations, ordinary imports and models
with settings. It rejects competing operator names, parameterized imports,
refinements, constants and type declarations.

The experimental statement `BranchImports.Via` requires the kernel to
reduce the link on the original exported graph and check the selected
claim on exactly that result. The ordinary and fair statements themselves
are unchanged. This adds a new source interpretation pending approval.
Agreement with Rust module resolution remains an external assumption.
None of the eleven models above needs this path.

## Controls

`just selection-proofs` takes the first four arguments. It checks the cohort,
independent examples with more than 10,000 states and inconclusive cases.
`just selection-engine` takes a release Spock binary and checks the
[selection controls](selection.spock), including a repeated model name and a
partial batch. The [import controls](selection_import.spock) exercise
the same imported predicate from opposite starts, nested bounds of zero
and one in opposite orders, and a partial batch. A [second source](selection_write.spock)
uses the import on a final write. Each strategy above has its own proof and
engine recipes. The expected results and model names are test data
only. No full-corpus result or coverage credit follows from these tests.
