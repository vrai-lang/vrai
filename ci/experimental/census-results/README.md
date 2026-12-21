# Draft fragment census (#606)

[Hosted run 50726205396](https://github.com/vrai-lang/vrai/actions/runs/50726205396)
used [the CI consumer](https://github.com/vrai-lang/vrai/commit/438ebb10e873ea0bb937335da2757ee38c263cf4)
and [the producer](https://github.com/vrai-lang/vrai/tree/c0281b60f2d649c10cdde29a34c16084d08becf1/ci/experimental/b0-compare).
Each of the three shards returned 98 current and 88 historical identities.
The [frozen inventory](frozen/50726205396/inventory.json) records the
decisions and blockers emitted in that run. The
[comparison with run 50717564574](spec-refines.md) lists the 70
changed identities in each snapshot and links all three shard jobs.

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
[frozen summary](frozen/50726205396/summary.json) lists matching identities. The combined estimate
is an upper bound under the producer's assumptions. It establishes
neither a grammar decision nor certification.

## Spec and refinement settings

The [producer](https://github.com/vrai-lang/vrai/blob/c0281b60f2d649c10cdde29a34c16084d08becf1/ci/experimental/b0-compare/census.py#L191-L195)
now reads the separate `Spec` and `Refines` entries. In each snapshot
48 identities have `setting-spec` and 33 have `setting-refinement`.
Eleven have both. The previous report incorrectly showed zero for
each. All 558 exact decisions, all seven opportunity scenarios and
both B1 candidate sets are unchanged.

## Correction

The earlier [header and invariant correction](frozen/50717564574/)
remains in effect.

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
There are 226 distinct nonempty blocker sets in the current snapshot and
200 in the historical snapshot. The [report](report.md) ranks them by
frequency. Occurrences overlap and cannot be added to estimate gains.

| Producer category | Blocker | Current | Historical |
| --- | --- | ---: | ---: |
| Harmless | Unused extra type | 60 | 60 |
| Harmless | Expected verdict setting | 46 | 36 |
| Requires support | Extra type referenced elsewhere | 244 | 229 |
| Requires support | Extra constant referenced elsewhere | 181 | 169 |
| Requires support | Assumptions | 97 | 96 |
| Requires support | Spec setting | 48 | 48 |
| Requires support | Refinement setting | 33 | 33 |
| Requires support | Explicit fairness | 71 | 67 |
| Requires support | Strict fairness admission | 104 | Unavailable |

Blocker completeness is relative to the catalog. Scans include unused
members. Historical fairness may be undercounted because only the current
snapshot has strict-admission data. The producer supplies a combined
surface estimate but no standalone opportunity estimates for sets, maps,
atomic domains or assumptions.

## Evidence

The [initial run](frozen/50715670738/), [header and invariant correction](frozen/50717564574/)
and [spec and refinement correction](frozen/50726205396/) retain the
original hosted bytes and checksums. The latest
[classifier manifest](frozen/50726205396/classifier.json) covers all 20
producer files, including the fairness data. See the
[shared schema](../census/schema.md) for the partition and reproduction procedure.
