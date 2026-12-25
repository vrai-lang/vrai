# Loads whose starts were not evaluated

Experimental and unsigned. The [ledger](v11_load_coverage.tsv) has three models. `v11/` cannot load them, because its
proof of a load makes the kernel run `init` and compare the full list of starts. Here nothing runs `init`. The outcome is
`starts-not-evaluated`. It is not `loaded`, and it is no verdict.

| Model | CPU seconds | Peak MB | In `v11/` |
|---|---:|---:|---|
| `ewd998::six` | 9.9 | 1,275 | memory, at 12 GB |
| `least_circular_substring::medium` | 4.6 | 809 | memory, at 12 GB |
| `yo_yo_pruning::all_graphs` | 6.7 | 997 | memory, at 12 GB |

Each figure is for the proof and its audit, two processes one after the other under the 2,000 MB cap of `v11_sym`. The
peak is that of the proof. The machine was shared, at a load of about 160 on 16 cores.

## What a row says

`StartsNotEvaluated` in [StartFree.lean](StartFree.lean), for the scope, constraints and open requests of the row:

- The source is admitted, and these three are what it sets, as in a `SourceStatementV11.Claim`.
- There is a context without starts such that, for **any** run of `init`, the loader gives what `finishC` makes of that
  context and that run. This is `AroundC` of [V11Load](../v11_cert/V11Load.lean).

| | `resource` | `starts-not-evaluated` | `loaded` | `safe`, `violation` |
|---|---|---|---|---|
| Scope and constraints bound to the source | no | **yes** | scope | yes |
| Everything that the loader reads apart from the starts | no | **yes** | yes | yes |
| `init` runs through and gives a state | no | no | yes | yes |
| The number of starts | no | no | yes | no |
| Anything about a reachable state | no | no | no | yes |

So a row does not even say that `readC` succeeds. `controls.py` proves the statement for a model without a start, for one
whose `init` faults and for one that fails in its first state. From these it proves that neither a load nor safety follows.
`StartsNotEvaluated.bound` says what is missing for a load: a run of `init` that goes through and gives a state.

## Where it is refused

- **In Lean.** The statement is a proposition of its own. No theorem takes it to `BoundC`, `SafeC` or a `Claim`.
- **In the audit.** [StartFreeAudit](StartFreeAudit.lean) asks for this statement and no other, and refuses a root that
  runs `init` or uses a load, a verdict or a closure.
- **In the ledger.** `rows.py` refuses a row with another outcome, a count of starts, a column for states, no audited
  root, another scope, constraint or source than `v11/` and the pins have, or a model that `v11/` loads or refuses.
  [merge.py](../ledger/merge.py) calls it on every row, refuses this outcome from the three proof lanes, and leaves
  `proved_by` empty. So the row is in no count of verdicts or loads. A verdict of a proof lane replaces it.

A row is a text file, and the merge runs no Lean. A row that is well formed and was never proved passes it, as in every
lane. `just prove` and then `just rows check` find one, because the theorem is made from the columns.

## Running

```
just build BUILD LEAN
just prove BUILD OUT LEAN DUMP
just rows check OUT        # or write
just controls BUILD OUT LEAN DUMP
just rows-test
```

`prove` takes the `resource` rows of `v11/` that no other lane has proved. It uses the runner of `../v11_sym/prove.py`.
Lean is stock 4.37.0.

## Limits

- The count of starts in the `resource` rows of `v11/` is what its search printed. No theorem has it, here or there.
- `states` in `../ledger/coverage.tsv` is a count by the engine, for these rows as for those that only load.
- All three models are over the cap of 2,000 states. A verdict needs a symbolic proof, which checks `init` as well.
