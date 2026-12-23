# #557 tuple induction census with multiple starts

Baseline census revision `650f6e9801c4c8a73b6294aea5d5930d51bd1536`.
The [induction-census recipe](../justfile) takes a fresh absolute output
directory under `/private/tmp`, the lane guard, stock Lean 4.37.0 and the
`ast_dump` executable. It first rebuilds the 53 pilot modules, including all
ten tuple successes, six controls and 96 audited roots. The census uses
none of those theorems as answers.

| Entry directory | Files | Identities | Safe | Unsupported | Unresolved | Resource-limited | Replayed violation |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| spock/examples | 28 | 63 | 0 | 63 | 0 | 0 | 0 |
| spock/specs | 138 | 231 | 2 | 229 | 0 | 0 | 0 |
| Total | 166 | 294 | 2 | 292 | 0 | 0 | 0 |

The corpus and exported graph hashes match the baseline. Two families
passed separate kernel proofs, up from one. Only the clock changed status.

| Identity | Baseline | Current proof time |
| --- | --- | ---: |
| `spock/specs/hour_clock.spock::hc` | Unsupported (12 starts) | 963 ms |
| `spock/specs/two_phase_handshake.spock::mc` | Safe | 1,379 ms |

Both census proofs used exactly `propext`, `Classical.choice` and `Quot.sound`.
These are source safety theorems for the quoted graphs. The clock checks the
generated range invariant across all 12 starts. Its `hc2` and `live` siblings
still stop on model entries. The only changed refusal is
`asynch_interface::three_data`, which now reaches the atom field `val`
after passing the six-start check. No loader outcomes changed.

The separate pilot build timed `clock_safe` at 973 ms and `pulse_safe` at
559 ms. The synthetic pulse fixture and scratch mutations are outside the
corpus. See [the proof boundary and controls](../generic/README.md).

## Evidence and interpretation

* [files.tsv](files.tsv) includes the zero-model file
  `spock/examples/effects/ring_spec.spock`. The hashes cover file bytes
  and the exported JSON line excluding its newline. [run.py](run.py) checks
  entry paths, unique model names and the ordered entry AST declarations
  against the exporter's model list. Imported declarations are not counted
  again. Parsing, exporting and the admission scan are outside the kernel.
* [models.tsv](models.tsv) has one row per entry path and declared model.
  [Census.lean](Census.lean) runs `TupleProof.read g m none` on every row.
  A failed read is diagnosed from `SourceSem.load`, then in the order of
  [tuple extraction](../generic/TupleRead.lean#L103-L132). Detail gives
  offending tags in source order, a byte span, a field, a count or a method.
  Unknown diagnostics and missing identities fail the run.
* Each admission gets a separate [Lean job](Attempt.lean.in) importing the
  tuple tactic and quoting the unmodified export. It runs `prove_tuple`
  with the requested slots, 4 million heartbeats, depth 8192, one thread and
  4096 MiB. The run requires both a successful exit and a transitive axiom
  audit. See `census/Census.log`, `census/Model181.{json,lean,log}` (clock)
  and `census/Model280.{json,lean,log}` (handshake)
  under the output directory. Times vary across runs.
* Failed induction gives no counterexample. Only a separate checked replay
  could establish a violation. There were no failed admissions to investigate.
  No replay search ran on unsupported inputs. The scan never infers a
  violation from `expect`, Rust lowering, or prior pilot witnesses. In
  particular the isolated stock reader and strengthened fixtures do not
  extend this census. Infrastructure errors stop the run.

## First refusals

The loader stopped 285 identities. Nine reached extraction, where seven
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
A later check can still fail. No grammar changes were tried.

| Tuple change | Identities at that check | Further obstacles visible in source |
| --- | ---: | --- |
| Map fields | 3 | Both lost_update models and tcommit need indexed updates, constructors and parameterized actions. |
| Atom fields | 1 | asynch_interface also needs bounded fields and quantified actions. |
| Sequence field | 1 | generic_pipeline also uses higher-order operations. |
| Range slots on tuples | 1 | die_hard also uses state-dependent locals and min. |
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
