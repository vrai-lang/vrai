# Draft fragment census (#606)

[Hosted run 50717564574](https://github.com/vrai-lang/vrai/actions/runs/50717564574)
used [the CI consumer](https://github.com/vrai-lang/vrai/commit/6d9f09a5de496ab534b6827de715fce209126100)
and [the producer](https://github.com/vrai-lang/vrai/tree/93cf495066d3af0b5e9092e8f546f1eb1232b4c0/ci/experimental/b0-compare).
Each of the three shards returned 98 current and 88 historical identities.
The [frozen inventory](frozen/50717564574/inventory.json) records the
decisions and blockers emitted in that run.

## Exact static eligibility

| Frozen rule | Current (294) | Historical (264) |
| --- | ---: | ---: |
| B0 | 0 | 0 |

All 558 decisions agree with the frozen #605 eligibility records. The
installed-route cross-check is separate.

## Estimated coverage

| Extension set | Current (294) | Historical (264) |
| --- | ---: | ---: |
| Harmless declarations and settings only | 0 | 0 |
| Integer fields, named fields, deadlock, fairness or quantification, each tested separately with harmless additions | 0 each | 0 each |
| Combined B1 language surface | 27 (9.2%) | 13 (4.9%) |

The [current B1 candidate table](b1-candidates.md) lists all 27 identities
by number of semantic blocker kinds and shows harmless items separately.
The [draft certificate estimates](b1-opportunities.md) account for
continuation containment, capture restrictions and earlier certificates.

The producer includes B0 in each scenario. Since B0 has no matches here,
the estimated totals also give the additional reach over B0. The
[frozen summary](frozen/50717564574/summary.json) lists matching identities. The combined estimate
is an upper bound under the producer's assumptions. It establishes
neither a grammar decision nor certification.

## Correction

The [first run](frozen/50715670738/) reported four invalid zeros across
two snapshots. Its producer declared the header and invariant shape
checks without implementing them. The corrected producer also records
absent invariant settings separately.

| Blocker | Current (294) | Historical (264) |
| --- | ---: | ---: |
| `model-header-not-plain` | 55 | 50 |
| `setting-invariants-shape` | 9 | 9 |
| `setting-invariants-absent` | 91 | 89 |

The shape counts include all nine explicit empty invariant lists in
each snapshot of [history_idioms.spock](https://github.com/vrai-lang/vrai/blob/f43eaed74f3820f9f85fc8a578dba2cc03ef6a4c/spock/specs/history_idioms.spock#L140-L186).
The exact B0 decisions are unchanged. The combined B1 estimate fell
from 33 to 27 current identities and from 18 to 13 historical identities.
Every removed identity gained only the missing invariant setting blocker.
No identity entered the cohort.

| Entry | Model | Removed from |
| --- | --- | --- |
| `specs/asynch_interface.spock` | `three_data` | Both snapshots |
| `specs/channel.spock` | `three_data` | Both snapshots |
| `specs/fair_recovery.spock` | `plant` | Both snapshots |
| `specs/history_read_index.spock` | `flat` | Current only |
| `specs/hour_clock.spock` | `hc` | Both snapshots |
| `specs/kvstore.spock` | `three_keys` | Both snapshots |

## Overlapping blockers

The producer recorded control flow, arithmetic or comparison, and
quantification together for 277 current and 250 historical identities.
There are 225 distinct nonempty blocker sets in the current snapshot and
199 in the historical snapshot. The [report](report.md) ranks them by
frequency. Occurrences overlap and cannot be added to estimate gains.

| Producer category | Blocker | Current | Historical |
| --- | --- | ---: | ---: |
| Harmless | Unused extra type | 60 | 60 |
| Harmless | Expected verdict setting | 46 | 36 |
| Requires support | Extra type referenced elsewhere | 244 | 229 |
| Requires support | Extra constant referenced elsewhere | 181 | 169 |
| Requires support | Assumptions | 97 | 96 |
| Requires support | Explicit fairness | 71 | 67 |
| Requires support | Strict fairness admission | 104 | Unavailable |

Blocker completeness is relative to the catalog. Scans include unused
members. Historical fairness may be undercounted because only the current
snapshot has strict-admission data. The producer supplies a combined
surface estimate but no standalone opportunity estimates for sets, maps,
atomic domains or assumptions.

## Evidence

The [initial artifact](frozen/50715670738/) and the
[corrected artifact](frozen/50717564574/) are byte-for-byte copies of the
hosted outputs. Each has its own checksums. The corrected
[classifier manifest](frozen/50717564574/classifier.json) covers all 20
producer files, including the fairness data. See the
[shared schema](../census/schema.md) for the partition and reproduction procedure.
