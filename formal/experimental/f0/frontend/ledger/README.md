# One ledger for the v1.1 frontend

[coverage.tsv](coverage.tsv) has one row for each of the 294 identities. `just write` joins it from
the ledgers of the three proof lanes and the CLI, and `just check` fails if it is stale. No proof was
run to make it. Each row repeats what a lane established and names the lane.

| Lane | Ledger | Run at | SHA-256 of the evidence manifest |
|---|---|---|---|
| `v11`, search in Lean | [v11](../v11/v11_coverage.tsv) | `98f8848b4` | `dd7e976a94a4eecb2086beed9e46348f32328405f8e2628e716ef9f615ebd1cf` |
| the same, 13 models that it could not read before | | `c4e124911` | `1d00320ffe3e7c5b8b22cf5de7a8493ea727976d3741d6fd32106107d9a3ade6` |
| `v11_cert`, states and traces of the engine | [v11_cert](../v11_cert/v11_cert_coverage.tsv) | `1ef08dce4` | `04cf3e96025f01b92f1efbad0b539c0d957b1ef8501a8e18ea311b50274d67e4` |
| the same, the 7 models that `just prove` still runs | | `2a30d4940` | `06720dac13764a102df3b17e2a1d9c25fc8900de14153a7ad71618c15da93315` |
| `v11_sym`, symbolic induction | [results](../v11_sym/results.tsv) | `d5fcf8d68` | see [its README](../v11_sym/README.md) |
| the CLI | [corpus](../cli/corpus.tsv) | `10a5e4b1a` | see [its README](../cli/README.md#measured-results) |

| Count | Value | Wave 9 | Meaning |
|---|---:|---:|---|
| `L10` | **221** | 209 | Outcomes that Lean's kernel accepted: 182 safe and 39 violations. 187 from `v11` alone, 10 from `v11_cert` alone, 14 from both, 10 from `v11_sym` |
| `F10` | **53** | 50 | Those that leave out no setting |
| `C10` | **178** | 148 | Conclusions of the CLI, all 294 run |
| `R10` | **27** | 39 | Models that no lane reads |

The other 46 only load (41) or exhaust memory or stack (5). All 52 outcomes of v1.0.1 hold, each with
a proof of agreement. Where two lanes decided the same model, their outcomes, state counts and
failures are equal, and no conclusion of the CLI contradicts Lean. `merge.py` stops otherwise.

Every proof of the three lanes is about states and leaves `step_properties` out. The CLI covers them. So where a model
sets them, its claim says more than the row, and `cli_steps` says what:

| `cli_steps` | Rows | Meaning |
|---|---:|---|
| `holds` | 18 | Every step satisfies the properties |
| `empty` | 6 | The setting lists none |
| `false:n`, `fault:n` | 7, 0 | The property at place `n` fails on a step. The row stays `safe`, because every state is, and `cli` says `refuted` |
| `unsettled` | 6 | A state fails first |

With them the CLI has 43 conclusions that leave out no setting, 13 more than before: 41 without and 2 with constraints.
`F10` counts proofs of the lanes, so it did not change. `merge.py` stops if the CLI covers step properties that a row does
not omit, or refutes a safe row for any reason but a step.

`v11_sym` has two more proofs, `stock_ledger::large` and `simple::eight`. Their models are not among
the 294, so they do not count here.

## The cap of 2,000 states

No closure of more than 2,000 states is replayed any more. The column `over_cap` says what that means
for a row:

- `kept`, 38 rows: a closure over the cap that was finished before there was one. It counts, and is
  not run again. The CLI concludes none of them.
- `symbolic`, 10 rows: a proof that lists no states. The CLI concludes all of them.
- `deferred`, 45 rows: over the cap and unfinished. It needs a proof of that kind.

One row has no outcome although it is not known to be over the cap: `inner_serial::mc`, whose search ran out of
time. The engine counts 195 states.

`states` is `>n` where counting stopped. For six models no lane recorded a count, so
[bounds.tsv](bounds.tsv) has one from `spock check --max-distinct 20000`. It decides only between
`deferred` and nothing. The 219 million states of `ewd998::four` are the figure in the notes of the spec.
