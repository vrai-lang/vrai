# #557 tuple induction census with finite maps

Baseline census revision `d12c3588ddb78c2ca6d2b9e5f667711521a7fde0`.
The [induction-census recipe](../justfile) takes a fresh absolute output
directory under `/private/tmp`, the lane guard, stock Lean 4.37.0 and the
`ast_dump` executable. It first rebuilds the 62 pilot modules, including all
12 tuple successes, 15 control groups and 127 audited roots. The census uses
none of those theorems as answers.

| Entry directory | Files | Identities | Safe | Unsupported | Unresolved | Resource-limited | Replayed violation |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| spock/examples | 28 | 63 | 0 | 63 | 0 | 0 | 0 |
| spock/specs | 138 | 231 | 4 | 227 | 0 | 0 | 0 |
| Total | 166 | 294 | 4 | 290 | 0 | 0 | 0 |

All 166 source and export hashes and all 294 identities match the baseline.
Only transaction commit changed status. All 290 remaining refusals match.

| Identity | Baseline | Current proof time |
| --- | --- | ---: |
| `spock/specs/asynch_interface.spock::three_data` | Safe | 2,335 ms |
| `spock/specs/hour_clock.spock::hc` | Safe | 1,610 ms |
| `spock/specs/tcommit.spock::three_rms` | Unsupported (map field) | 2,312 ms |
| `spock/specs/two_phase_handshake.spock::mc` | Safe | 1,798 ms |

All four source safety proofs used exactly `propext`, `Classical.choice`
and `Quot.sound`. The separate pilot build timed the transaction commit
proof at 2,252 ms, the omitted alternative at 432 ms and the weakened
guard at 2,659 ms. Synthetic fixtures and scratch mutations are outside
the corpus. See [finite map induction](../generic/finite-maps.md).

## Evidence and interpretation

* [files.tsv](files.tsv) includes the zero-model file
  `spock/examples/effects/ring_spec.spock`. The hashes cover file bytes
  and the exported JSON line excluding its newline. [run.py](run.py) checks
  entry paths, unique model names and the ordered entry AST declarations
  against the exporter's model list. Imported declarations are not counted
  again. Parsing, exporting and the admission scan are outside the kernel.
* [models.tsv](models.tsv) has one row per entry path and declared model.
  [Census.lean](Census.lean) tries `TupleProof.read g m none` and
  falls back to [readMap](../generic/MapRead.lean) on refusal.
  A failed read is diagnosed from `SourceSem.load`, then in the order of
  [tuple extraction](../generic/TupleRead.lean#L137-L181). Detail gives
  offending tags in source order, a byte span, a field, a count or a method.
  Unknown diagnostics and missing identities fail the run.
* Each admission gets a separate [Lean job](Attempt.lean.in) importing the
  tuple tactic and quoting the unmodified export. It runs `prove_tuple`
  with the requested slots, 4 million heartbeats, depth 8192, one thread and
  4096 MiB. The run requires both a successful exit and a transitive axiom
  audit. See `census/Census.log`, `census/Model80.{json,lean,log}` (interface),
  `census/Model181.{json,lean,log}` (clock), `census/Model273.{json,lean,log}` (commit)
  and `census/Model280.{json,lean,log}` (handshake)
  under the output directory. Times vary across runs.
* Failed induction gives no counterexample. Only a separate checked replay
  could establish a violation. There were no failed admissions to investigate.
  No replay search ran on unsupported inputs. The scan never infers a
  violation from `expect`, Rust lowering, or prior pilot witnesses. In
  particular the isolated stock reader and strengthened fixtures do not
  extend this census. Infrastructure errors stop the run.

## First refusals

The loader stopped 285 identities. Nine reached extraction, where five
stopped. Each row contributes to exactly one count.

| Loader gap | Count |
| --- | ---: |
| frame: model entry | 101 |
| frame: model base | 51 |
| frame: declaration | 43 |
| frame: one entry unit, no imports | 43 |
| construct: constant value on the declaration | 11 |
| construct: range bounds | 10 |
| construct: record type | 9 |
| construct: expression | 7 |
| frame: init | 7 |
| name: None | 2 |
| construct: destination type | 1 |

## Ranked opportunities

These are upper bounds on additional coverage from clearing a first check.
A later check can still fail. These remaining extensions were not tested.

| Tuple change | Identities at that check | Further obstacles visible in source |
| --- | ---: | --- |
| Mixed map layouts | 2 | Both lost_update models combine an integer with two maps and update fields simultaneously. |
| Sequence field | 1 | generic_pipeline also uses higher-order operations. |
| State-dependent local | 1 | die_hard also uses min and record shorthand. |
| Match in next | 1 | fair_recovery::plant also needs nested choice, action arguments and a self branch. |

For the two coarse frame checks, the first unsupported declaration is
`Spec` (37), `Trait` (4) or `Test` (2). The following table ranks single
model keys by how many identities have **only that unsupported key**
among their entries. The first column of counts also includes mixed cases.
Counts come from the ordered detail tags in the manifest.

| Key | First | Sole unsupported key |
| --- | ---: | ---: |
| properties | 36 | 9 |
| expect | 8 | 8 |
| constraints | 19 | 7 |
| fairness | 12 | 7 |
| step_properties | 13 | 5 |
| symmetry | 5 | 5 |
| inductive | 4 | 3 |
| terminal | 3 | 2 |
| hidden | 1 | 0 |

Inheritance and imports affect 51 and 43 identities respectively before
these keys are examined. They require separate loader work. None of the
counts licenses dropping declarations, constraints or property requests.
The certification driver would need checked scope handling and separate
unsupported, unresolved and replay outcomes before using these observations.
