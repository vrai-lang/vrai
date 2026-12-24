# Wave 12S: symbolic counting, handoff for 12C

Branch `codex/fe-w12-s-sym`, from `db3aa0a9e`. **Not independently reviewed.** Only files of `v11_sym/` differ. The two
targets here do not depend on `binary_search`, which has commits of its own.

| Commit | What |
|---|---|
| `104e333d2` | The rules: marks, sets and comprehensions over unknown elements, `duties`, facts in frames |
| the next one | `barriers::six` and `readers_writers::three`: hints, rows, broken sources, results |

New trusted code: `Dom.mark` and `Bit.any` in `SymValue`, `overAll` in `SymLinear`, `sToSet`, `sTable`, `sTest`, `sGather`
in `SymEval` with their `_agrees` theorems in `SymSound`, `Frame.facts`, and `Own`, `duties`, `owed_stands` in `SymInduct`.

## The new targets

| Target | Scope | States | CPU s | of these the writer | Peak MB | Theorems |
|---|---|---|---|---|---|---|
| `barriers::six` | projected | 29279 | 459.9 | 80.9 | 1462 | 196 |
| `readers_writers::three` | projected | 21527 | 600.2 | 20.2 | 1674 | 900 |

Both are Projected, for 12C as `.Projected` claims with these settings left out:

```text
barriers::six           refines@6:spock/specs/barrier.spock#main:State::as_barrier
readers_writers::three  fairness@4, properties@5
```

- **Sources** (SHA-256 of the file, then of the decoded graph): `barriers.spock`
  `5a385106d8ba21c38264161fcaea222b6baad3fd6bf328cf0d2275f842e2008b`,
  `1dbd91d16de1fc759718fe0290600aaa3f8dce3a70b323b4f9a381ea7628312d`. `readers_writers.spock`
  `073db37529b3f641ee160b156d47cd8ffb57e67e4c8aad7b89799a7c802c5fc2`,
  `814bb27b708f03af8c6362749f1156f433cc1761931f66ccb60527ee905d41e5`.
- **Proof root**: `result` in the generated `Proof.lean`, a `SourceStatementV11.Claim ... .safe` by `F0.V11.Sym.safe`.
- **Audit** of each: `axioms [propext, Classical.choice, Quot.sound], legacy 0/0, search 0/0`, `HINTS 0/0`, `closures 0`.
- **Command**: `just prove-some BUILD OUT LEAN DUMP WRITER barriers::six readers_writers::three`, with `JOBS=n`.
- **No new module.** `cli/check.py` and `cache_build.py` need the same `Sym*` modules as before.

What the hints say:

- `barriers`: `counted` ties `rendezvous` and the two gates to the numbers of processes in each phase. A set
  such as `{p for p in Proc if self.pc[p] in S}` is a sum of one mark for each process, and a step changes one `pc`.
  `held` is the lock, `opened` the bounds of the gates, `phase` that the two gates are not both in use. Deadlock is
  checked: in every case some process moves.
- `readers_writers`: `once` says that no pair of kind and actor waits twice, so at most 6 requests wait. The sequence
  has 6 places. That a seventh is never needed is part of the proof of `try_read` and `try_write`.

## Broken sources

`just mutants BUILD OUT LEAN DUMP WRITER`:

| Kind | What |
|---|---|
| no certificate | barriers::six, the first gate opens for one process only: step: clause 1 of invariant 3 is lost at action 6 / element [0,1] / action 5; counterexample to induction: the successor leaves the invariant, so the hint is not inductive, which refutes no model |
| violation | barriers::six, small, the first gate opens for one process only, const N = 2: a trace of 11 states to false:4 |
| no certificate | barriers::six, the second gate opens for one process too many: step: clause 0 of invariant 3 is lost at action 6 / element [0,1] / action 5; counterexample to induction: the successor leaves the invariant, so the hint is not inductive, which refutes no model |
| violation | barriers::six, small, the second gate opens for one process too many, const N = 2: a trace of 22 states to false:3 |
| no certificate | readers_writers::three, a writer does not wait for the readers: step: clause 0 of invariant 1 is lost at action 5 / arm 2 / action 3; counterexample to induction: the successor leaves the invariant, so the hint is not inductive, which refutes no model |
| violation | readers_writers::three, small, a writer does not wait for the readers, const NUM_ACTORS = 2: a trace of 5 states to false:1 |
| proved | readers_writers::queue: the set of the actors in a queue with repeated requests, 18.5 CPU s |
| violation | readers_writers::queue, small, a set has a request that waits twice two times: a trace of 3 states to false:1 |
| violation | readers_writers::queue, small, an actor waits with one kind only: a trace of 3 states to false:1 |

For each of the three broken sources the kernel proves `never : ∀ t, stepCheck context hint t = false`, from one
step of the model that starts in a state of the hint's invariant and leaves it. The state need not be reachable, so
that refutes no model. The violation is a separate `Claim ... (.violation trace failure)` of a small model, replayed by
the kernel from a start, and the same small model of the unchanged source is safe in the same search.

## Checks

All on one cold build with `-DwarningAsError=true`, by the recipe of the same name: `controls` (261), `toy`, `weak` (2 refused),
`diagnose` (9), `edges` (25), `mutants` (above) and `prove` (below). `v11/pins.py`: 33/33 inputs and 2/2 inventories
unchanged, and since `db3aa0a9e` only files of `v11_sym/` differ.

## All targets with this checker

| Target | Scope | States | CPU s | of these the writer | Peak MB | Theorems |
|---|---|---|---|---|---|---|
| `acp_sb::three_participants` | projected | 54944 | 7.2 | 0.0 | 1057 | 4 |
| `acp_sb::decision_reached_no_fault` | projected | 54944 | 7.5 | 0.0 | 1062 | 4 |
| `acp_sb::ac5` | projected | 54944 | 8.1 | 0.0 | 1062 | 4 |
| `stock_ledger::large` | full | 70001 | 4.8 | 0.0 | 562 | 4 |
| `chameneos::four` | full | 34534 | 37.9 | 0.4 | 1188 | 20 |
| `simple::eight` | full | - | 12.3 | 0.1 | 1002 | 8 |
| `simple_regular::eight` | full | 277726 | 35.5 | 0.4 | 934 | 28 |
| `ewd998::small` | projected | 1520618 | 58.6 | 0.5 | 1563 | 22 |
| `ewd998::small_live` | projected | 1520618 | 53.9 | 0.5 | 1563 | 22 |
| `ewd998::four` | projected | 219000000 | 177.9 | 4.0 | 1750 | 59 |
| `ewd998::five` | projected | - | 945.0 | 37.1 | 1273 | 436 |
| `bakery::two_procs` | full | 655200 | 136.5 | 1.2 | 1475 | 65 |
| `voucher_transaction::redeem` | full | 4199 | 296.4 | 0.8 | 1292 | 198 |
| `voucher_transaction::cancel` | full | 4199 | 295.8 | 0.8 | 1291 | 198 |
| `voucher_transaction::transfer` | full | 4197 | 278.0 | 0.7 | 1289 | 196 |
| `nbacc_ray97::two` | full | 3016 | 127.6 | 0.2 | 1131 | 165 |
| `fifo::three_messages` | full | 3864 | 3.6 | 0.0 | 619 | 3 |
| `voucher_transaction::issue` | projected | 4199 | 317.4 | 0.8 | 1307 | 198 |
| `coffee_can::hundred_beans` | projected, step properties covered | 5150 | 7.2 | 0.1 | 800 | 5 |
| `coffee_can::thousand_beans` | projected, step properties covered | 501500 | 23.0 | 0.1 | 1709 | 7 |
| `barriers::six` | projected | 29279 | 459.9 | 80.9 | 1462 | 196 |
| `readers_writers::three` | projected | 21527 | 600.2 | 20.2 | 1674 | 900 |

`ewd998::five` passed 2 GB with the new checker at `piece=600`, in two theorems about the source state. Its row now
has `piece=300`: more theorems, less memory, more time.
