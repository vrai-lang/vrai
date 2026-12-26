# Can finite checking in Lean cover models up to 100,000 states?

Snapshot on 25 December 2026 at 19:13 UTC. Six finite rows and six temporal trials had published artifacts at inspection. Pending means the row had no artifact in this snapshot. The 100,000 states in this experiment were the trial budget.

Later on 25 December, Josh removed the 100,000-state ceiling for experimental finite source checking
([F0030](../F0030-proof-direction.md)). The default remains 10,000 distinct states. An explicit request can
be larger, up to the platform’s count range. The adjustable defaults of 10 minutes and 8 GB still apply.
A larger request guarantees neither completion nor a proof.

- Finite route: run [51825606260](https://github.com/vrai-lang/vrai/actions/runs/51825606260) at `4b2fb5d96e409c259b1f41259c8a10457efe12a9`
- Temporal properties: run [51831808535](https://github.com/vrai-lang/vrai/actions/runs/51831808535) at `da7ddd3db854d5110b6afd0c8d2d8593ecb7df40`

## Known before the run

- **Finite proofs of this size have been done.** `v11_cert` proved models of up to 90,882 states before the cap was set
  ([dijkstra_mutex::three](../../formal/experimental/f0/frontend/v11_cert/v11_cert_coverage.tsv), projected, 5,308 CPU seconds under an older statement). So the state count alone predicts the cost badly.
- **A higher cap does not decide temporal properties.** `Select.lean` has limits of its own for those: it searches for a proof
  up to 512 states, and the kernel is given at most 1,250 arcs in one piece. A model can therefore still leave properties or fairness open. Step properties and plain refinements are
  checked slice by slice like the states, so they can scale.
- Unverified models by cap, from [run 51806873653](https://github.com/vrai-lang/vrai/actions/runs/51806873653) at `d0b62e03b`, joining the 87 unverified results to [coverage.tsv](../../formal/experimental/f0/frontend/ledger/coverage.tsv) by file and model. Eligibility by size alone predicts no proof.

| Cap | Unverified models over 2,000 states and at or below the cap |
|---:|---:|
| 5,000 | 17 |
| 10,000 | 24 |
| 20,000 | 30 |
| 30,000 | 35 |
| 50,000 | 38 |
| 100,000 | 41 |

Another 32 unverified models have only a lower bound on their count, and 7 have none. Some of them may be under a cap too.

## What ran

The finite experiment started from `42985dedb`. It used one hosted job per model. The binary and Lean selector allowed 100,000 states. Induction was skipped. The process allowance rose from 120 to 7,200 CPU seconds with memory still limited to about 8 GB per process. Up to four processes ran concurrently. This isolates the finite route and changes scheduling. It is not a benchmark of the default command.

The figures below come from the published shard result, plan, process costs and file sizes. CPU sums Lean processes. Wall is elapsed request time rounded to seconds. Peaks are the largest Lean process, the largest recorded process overall and runner usage, in reported MB. The last column is the size of `cert.json` in decimal MB.

| Model | States | Scope | CPU s | CPU s/state | Wall s | Lean MB | Max process MB | Runner MB | Cert MB |
|---|---:|---|---:|---:|---:|---:|---:|---:|---:|
| `ddmin::ddmin_protocol` | 2,243 | Full including step property | 497 | 0.22 | 131 | 1,017 | 1,017 | 2,263 | 0.09 |
| `braf::braf` | 6,376 | Projected, omits steps, refinement and symmetry | 6,875 | 1.08 | 1,769 | 1,891 | 1,891 | 6,077 | 0.89 |
| `history_read_index::flat` | 10,872 | Full | 740 | 0.07 | 194 | 910 | 910 | 2,453 | 1.43 |
| `allocator_implementation::three_clients` | 17,701 | Projected, fairness and fair refinement pending | 9,116 | 0.51 | 2,389 | 1,726 | 2,071 | 5,207 | 11.10 |
| `stale_shrink::patient_waits_twice` | 43,348 | Full | 3,089 | 0.07 | 798 | 2,016 | 3,431 | 7,051 | 7.31 |
| `simplified_paxos::four_replicas` | 48,514 | **Pending**, finite shard 4 | | | | | | | |
| `dijkstra_mutex::three` | 90,882 | Projected, omits properties and fairness | 6,700 | 0.07 | 1,765 | 3,182 | 7,011 | 14,344 | 48.89 |

The longest single Lean process in the six results used 57.3 CPU seconds. Total work can still take hours of CPU. The largest runner peak leaves little headroom. The 6,376-state case cost more CPU than the 90,882-state one. Investigate the omitted duties on `braf` separately before attributing them to size.

## Temporal trials

The ordinary route constructs and checks the product graph as a unit. The experiment also tries a linear search and a proof split by state, using the same emptiness argument and changing the audited proof dependencies. `today` uses the existing search and check, `whole` uses linear search and the whole check, and `split` uses linear search and a split check.

| Job | States | Trial results and pending shards |
|---|---:|---|
| `span_tree::five_nodes` | 1,236 | 0 today and 1 whole hit a resource limit then projected away fairness and properties. 2 split returned Full in 494 s |
| `quicksort::three_values` | 4,548 | **3 split and 6 today pending** |
| `coffee_can::hundred_beans` | 5,150 | 4 split and 5 whole unverified, resource limit |
| `bcast_byz::four` | 14,424 | **7 split pending** |
| `nbacg_guer01::three` | 24,922 | **8 split and 9 whole pending** |
| `binary_search::five_values` | 27,953 | 10 split unverified, resource limit |

A local split trial on `ewd840::ring_of_3` motivated the experiment. It supplies no hosted result here. Separately, if the reader cannot interpret fairness, splitting the proof cannot recover the property. Check [language coverage](2026-12-25-language-gaps.md) before predicting upgrades.
