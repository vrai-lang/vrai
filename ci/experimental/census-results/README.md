# Frozen fragment census (#606)

[Hosted run 50715670738](https://github.com/vrai-lang/vrai/actions/runs/50715670738)
used [the CI consumer](https://github.com/vrai-lang/vrai/commit/392db4d66fc10810a1a51df0e70f61785c140d41)
and [the producer](https://github.com/vrai-lang/vrai/tree/cb5005d64a8c1247458fbf22fdc8121d0365fe95/ci/experimental/b0-compare).
Each of the three shards returned 98 current and 88 historical identities.
The [inventory](inventory.json) records all decisions and overlapping blockers.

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
| Combined B1 language surface | 33 (11.2%) | 18 (6.8%) |

The [current B1 candidate table](b1-candidates.md) lists all 33 identities
by number of semantic blocker kinds and shows harmless items separately.

The producer includes B0 in each scenario. Since B0 has no matches here,
the estimated totals also give the additional reach over B0. The
[summary](summary.json) lists matching identities. The combined estimate
is an upper bound under the producer's assumptions. It establishes
neither a grammar decision nor certification.

## Overlapping blockers

The producer recorded control flow, arithmetic or comparison, and
quantification together for 277 current and 250 historical identities.
There are 218 distinct nonempty blocker sets in the current snapshot and
192 in the historical snapshot. The [report](report.md) ranks them by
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

The seven files from the aggregate artifact are unchanged.
[SHA256SUMS](SHA256SUMS) covers all six outputs. The
[classifier manifest](classifier.json) covers all 17 producer files,
including the fairness data. See the [shared schema](../census/schema.md)
for the partition and reproduction procedure.
