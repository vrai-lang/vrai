# Wave 12S: symbolic counting and arithmetic, handoff for 12C

Branch `codex/fe-w12-s-sym`, from `db3aa0a9e`. **Not independently reviewed.** Only files of `v11_sym/` differ. The first two
targets do not depend on `binary_search`, whose rules have commits of their own.

| Commit | What |
|---|---|
| `104e333d2` | The rules for counting: marks, sets and comprehensions over unknown elements, `duties`, facts in frames |
| `2b0d1a27f` | `barriers::six` and `readers_writers::three`: hints, rows, broken sources, results |
| `3a0e0e97a` | The rules for an unknown index: halves, places, ranges with unknown ends |
| `9fd30485d` | The rule for `sorted_seqs`: a set by its kinds of element (`SymCover`) |
| the next one | `binary_search::five_values`: hint, row, broken sources, results of all targets |

New trusted code, for the review:

- Counting: `Dom.mark` and `Bit.any` in `SymValue`, `overAll` in `SymLinear`, `sToSet`, `sTable`, `sTest`, `sGather` in
  `SymEval` with their `_agrees` theorems in `SymSound`, `Frame.facts`, and `Own`, `duties`, `owed_stands` in `SymInduct`.
- Division: `Cube.half`, `sHalf` (`half_sound`, `half_agrees`), `Hint.halves`, `Hint.room` (`room_sat`).
- Unknown index: `sPlace`, `sWalk` (`place_agrees`).
- Ranges with unknown ends: `sOver`, `sSpan`, `sSpanned` (`over_agrees`). **This rule is not in the brief.** `inv` has
  `exists i in self.low..=self.high`, and value by value it was not proved in 4,000 cases.
- Sets by kinds: `SymCover` (`cover_sound`), `Cert.cover`, `Pick.member`.

## The new targets

| Target | Scope | States | CPU s | of these the writer | Peak MB | Theorems |
|---|---|---|---|---|---|---|
| `barriers::six` | projected | 29279 | 525.4 | 102.3 | 1484 | 196 |
| `readers_writers::three` | projected | 21527 | 751.9 | 28.9 | 1676 | 900 |
| `binary_search::five_values` | projected | 27953 | 696.7 | 386.1 | 1040 | 165 |

All are Projected, for 12C as `.Projected` claims with these settings left out:

```text
barriers::six               refines@6:spock/specs/barrier.spock#main:State::as_barrier
readers_writers::three      fairness@4, properties@5
binary_search::five_values  properties@6, fairness@7
```

- **Sources** (SHA-256 of the file, then of the decoded graph): `barriers.spock`
  `5a385106d8ba21c38264161fcaea222b6baad3fd6bf328cf0d2275f842e2008b`,
  `1dbd91d16de1fc759718fe0290600aaa3f8dce3a70b323b4f9a381ea7628312d`. `readers_writers.spock`
  `073db37529b3f641ee160b156d47cd8ffb57e67e4c8aad7b89799a7c802c5fc2`,
  `814bb27b708f03af8c6362749f1156f433cc1761931f66ccb60527ee905d41e5`. `binary_search.spock`
  `91da6dea5b800f01733e669302f9f0e8d25a533ab99d7bacdcf9d9a4f704aa7e`,
  `9846ba90dde3bcaa15d835da031a7d91578669dedb837fc135858e2b68202849`.
- **Options**: those of `targets.tsv`. For `binary_search` `seq=8 ints=5 pin=9 piece=600 guards=200 own=8000 sets=1`.
- **Proof root**: `result` in the generated `Proof.lean`, a `SourceStatementV11.Claim ... .safe` by `F0.V11.Sym.safe`.
- **Audit** of each: `axioms [propext, Classical.choice, Quot.sound], legacy 0/0, search 0/0`, `HINTS 0/0`, `closures 0`.
- **Command**: `just prove-some BUILD OUT LEAN DUMP WRITER barriers::six readers_writers::three binary_search::five_values`,
  with `JOBS=n`.
- **One new module**: `SymCover`, which `SymCert` imports. `cli/check.py` and `cache_build.py` need it beside the others.

What the hints say:

- `barriers`: `counted` ties `rendezvous` and the two gates to the numbers of processes in each phase. A set
  such as `{p for p in Proc if self.pc[p] in S}` is a sum of one mark for each process, and a step changes one `pc`.
  `held` is the lock, `opened` the bounds of the gates, `phase` that the two gates are not both in use. Deadlock is
  checked: in every case some process moves.
- `readers_writers`: `once` says that no pair of kind and actor waits twice, so at most 6 requests wait. The sequence
  has 6 places. That a seventh is never needed is part of the proof of `try_read` and `try_write`.
- `binary_search`: `lower` and `upper` say that the value is not below `low` and not above `high`, `ordered` that neighbours
  are in order, `hit` that a result is a position of the value, `finished` that a search without a result has no place left.
  The step is proved for an unknown midpoint and the starts for 8 kinds of sequence. No sequence and no
  start is listed: the certificate of the starts has 8 parts for 6,430 of them. More than half of the time is the
  untrusted writer, which looks for the cases of `inv` at the source state.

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
| no certificate | binary_search::five_values, the value is read at another place than the midpoint: step: clause 0 of invariant 4 is lost at action 3 / arm 0 / action 1; counterexample to induction: the successor leaves the invariant, so the hint is not inductive, which refutes no model |
| violation | binary_search::five_values, small, the value is read at another place than the midpoint, const VALUES = {1, 2}; const MAX_SEQ_LEN = 3: a trace of 2 states to false:2 |
| no certificate | binary_search::five_values, the lower end passes over an element: step: clause 2 of invariant 0 is lost at action 3 / arm 0 / action 1; counterexample to induction: the successor leaves the invariant, so the hint is not inductive, which refutes no model |
| violation | binary_search::five_values, small, the lower end passes over an element, const VALUES = {1, 2}; const MAX_SEQ_LEN = 3: a trace of 2 states to false:1 |
| proved | readers_writers::queue: the set of the actors in a queue with repeated requests, 27.1 CPU s |
| violation | readers_writers::queue, small, a set has a request that waits twice two times: a trace of 3 states to false:1 |
| violation | readers_writers::queue, small, an actor waits with one kind only: a trace of 3 states to false:1 |
| refused | binary_search::five_values: the start without any one of its 8 kinds |
| refused | binary_search::five_values, the sequences are in any order: start: clause 0 of invariant 1 is lost at action 0 / kind 1 / element [0,1]; no counterexample to induction found |
| violation | binary_search::five_values, small, the sequences are in any order, const VALUES = {1, 2}; const MAX_SEQ_LEN = 2: a trace of 1 states to false:1 |

For each of the five broken steps the kernel proves `never : ∀ t, stepCheck context hint t = false`, from one
step of the model that starts in a state of the hint's invariant and leaves it. The state need not be reachable, so
that refutes no model. The violation is a separate `Claim ... (.violation trace failure)` of a small model, replayed by
the kernel from a start, and the same small model of the unchanged source is safe in the same search.

For the starts of `binary_search` the kernel proves that the certificate passes, and that it does not without any one of its
8 kinds, nor for the source with sequences in any order. That is about this certificate and not about every one.

## Checks

All on one cold build with `-DwarningAsError=true`, by the recipe of the same name: `controls` (301), `toy`, `weak` (2 refused),
`diagnose` (9), `edges` (25), `mutants` (above) and `prove` (below). The writer was built once more after that cold build, for a
better search for counterexamples. No proof may import it. `v11/pins.py`: 33/33 inputs and 2/2 inventories
unchanged, and since `db3aa0a9e` only files of `v11_sym/` differ.

## All targets with this checker

| Target | Scope | States | CPU s | CPU s before `binary_search` | Writer, CPU s | Peak MB | Theorems |
|---|---|---|---|---|---|---|---|
| `acp_sb::three_participants` | projected | 54944 | 12.2 | 7.2 | 0.1 | 1061 | 4 |
| `acp_sb::decision_reached_no_fault` | projected | 54944 | 11.9 | 7.5 | 0.0 | 1065 | 4 |
| `acp_sb::ac5` | projected | 54944 | 12.6 | 8.1 | 0.1 | 1065 | 4 |
| `stock_ledger::large` | full | 70001 | 5.9 | 4.8 | 0.0 | 563 | 4 |
| `chameneos::four` | full | 34534 | 47.7 | 37.9 | 0.5 | 1190 | 20 |
| `simple::eight` | full | - | 16.6 | 12.3 | 0.1 | 1003 | 8 |
| `simple_regular::eight` | full | 277726 | 43.7 | 35.5 | 0.5 | 935 | 28 |
| `ewd998::small` | projected | 1520618 | 67.1 | 58.6 | 0.7 | 1566 | 22 |
| `ewd998::small_live` | projected | 1520618 | 56.6 | 53.9 | 0.5 | 1565 | 22 |
| `ewd998::four` | projected | 219000000 | 235.2 | 177.9 | 5.8 | 1755 | 59 |
| `ewd998::five` | projected | - | 1307.2 | 945.0 | 67.1 | 1283 | 436 |
| `bakery::two_procs` | full | 655200 | 189.1 | 136.5 | 2.0 | 1479 | 65 |
| `voucher_transaction::redeem` | full | 4199 | 395.3 | 296.4 | 1.4 | 1295 | 198 |
| `voucher_transaction::cancel` | full | 4199 | 412.3 | 295.8 | 1.2 | 1296 | 198 |
| `voucher_transaction::transfer` | full | 4197 | 361.2 | 278.0 | 1.3 | 1291 | 196 |
| `nbacc_ray97::two` | full | 3016 | 165.9 | 127.6 | 0.4 | 1135 | 165 |
| `fifo::three_messages` | full | 3864 | 7.8 | 3.6 | 0.1 | 622 | 3 |
| `voucher_transaction::issue` | projected | 4199 | 385.9 | 317.4 | 1.3 | 1311 | 198 |
| `coffee_can::hundred_beans` | projected, step properties covered | 5150 | 9.4 | 7.2 | 0.1 | 803 | 5 |
| `coffee_can::thousand_beans` | projected, step properties covered | 501500 | 29.6 | 23.0 | 0.1 | 1718 | 7 |
| `barriers::six` | projected | 29279 | 525.4 | 459.9 | 102.3 | 1484 | 196 |
| `readers_writers::three` | projected | 21527 | 751.9 | 600.2 | 28.9 | 1676 | 900 |
| `binary_search::five_values` | projected | 27953 | 696.7 | - | 386.1 | 1040 | 165 |

This run shared the machine with other work, at a load average near 100. The checker did not get slower: side by side at the
same load, the builds before and after `binary_search` took 51.7 and 52.1 CPU s for `chameneos::four`, 182.3 and 182.6 for
`bakery::two_procs`, and 176.7 and 177.4 for `nbacc_ray97::two`.

`ewd998::five` has `piece=300`, because in larger pieces two theorems about its source state passed 2 GB.
