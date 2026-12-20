# Full-corpus certification baseline (#586)

Phase 1 is the accounting. It enumerates every identity before anything runs, so the
F0029 run of phase 2 cannot drop a selection without failing aggregation.

An identity is an entry file under `spock/examples` or `spock/specs`, paired with one model
the exporter lists for it. [`inventory.py`](inventory.py) reads each snapshot from
`git archive` with replacement refs disabled. For every identity it records:

* the import graph: each file's path, module, SHA-256 and `use` imports;
* the base chain and the effective settings after `..base;` replacement, with the model
  that set each one;
* the ordered request identities, `KEY[i]:ITEM` over `assumptions`, `invariants`,
  `step_properties`, `properties`, `inductive`, `rankings` and `refines`.

## Snapshots

| Snapshot | Revision | Entries | Identities | Requests | Inventory SHA-256 |
| --- | --- | ---: | ---: | ---: | --- |
| [pinned](snapshots/pinned.json) | `8fa28feb6` | 153 | 264 | 751 | `2b19640fc3c090b5` |
| [current](snapshots/current.json) | `f43eaed74` (origin/main) | 166 | 294 | 817 | `04fd61b5dd634768` |

* **Pinned snapshot.** It reproduces exactly the 264 identities of
  [research/translation-gaps](../../research/translation-gaps/inventory.jsonl), and the run
  checks that on every build. Its request counts match that census: 327 invariants, 42 step
  properties, 37 refinements and 151 temporal properties. It also has 162 assumptions,
  24 inductive entries and 8 rankings.
* **Current snapshot.** It is enumerated independently, from its own archive listing.

[`changes.json`](snapshots/changes.json) lists the differences between the snapshots:

* 30 identities added, in 13 new entries;
* 0 identities removed;
* 112 identities whose import graph bytes changed. Some of those changed only in an
  imported file (15, such as ewd840 through sync_termination_detection), and 21 changed their
  effective settings. None changed its requests;
* 152 identities unchanged.

An identity with changed bytes is a different identity for accounting. Answers never move
between snapshots by name.

Both inventories were enumerated with the exporter whose SHA-256 is `bcfd7cf35db08bb9`,
recorded in each inventory. `just verify DUMP OUT` rebuilds both at their recorded revisions
and requires identical bytes.

## Rows

[`rows.py`](rows.py) defines one row per identity. A row names:

* its snapshot, revision and inventory digest;
* the identity and its source digest;
* an outcome;
* a verdict, plus the failing request for a violation;
* per-request outcomes;
* wall time and peak memory for each stage.

The outcomes are:

| Outcome | Meaning |
| --- | --- |
| `ordinary_rust` | the Rust checker answered |
| `engine_certificate` | a certificate bound to an actual engine run |
| `proof_only` | a checked proof with no engine run |
| `unsupported` | a construct outside the fragment |
| `load_failure` | the source did not load |
| `resource_exhausted` | a state, memory or time budget ran out |
| `open_obligation` | an obligation was neither closed nor refuted |
| `verifier_failure` | evidence did not check |
| `unavailable` | the needed path cannot run here |
| `unrun` | not yet attempted |

Only the first three outcomes carry a verdict (`safe` or `violation`).

Aggregation fails in any of these cases:

* a row is missing, duplicated or outside the inventory;
* a row's snapshot, revision or inventory digest differs from the inventory's;
* a row's source digest differs, so a receipt from changed sources cannot be reused;
* a row's request accounting differs from the inventory.

Phase 1 aggregates to 264 and 294 `unrun` rows.

```sh
just test
just inventory DUMP CURRENT_REVISION OUT
just unrun snapshots/pinned.json OUT/pinned.jsonl
just aggregate snapshots/pinned.json ROWS OUT/pinned-aggregate.json
```
