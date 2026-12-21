# Draft fragment census (#606)

**Correction pending a hosted rerun.** The producer declared two blocker
categories without implementing either check. The four zeros for these
categories in the [original report](frozen/50715670738/report.md) and
[original summary](frozen/50715670738/summary.json) are incorrect.

| Blocker | Current (294) | Historical (264) |
| --- | --- | --- |
| `model-header-not-plain` | Unknown (not implemented) | Unknown (not implemented) |
| `setting-invariants-shape` | Unknown (not implemented) | Unknown (not implemented) |

Both the [current](https://github.com/vrai-lang/vrai/blob/f43eaed74f3820f9f85fc8a578dba2cc03ef6a4c/spock/specs/history_idioms.spock#L140-L186)
and [historical](https://github.com/vrai-lang/vrai/blob/8fa28feb63178f2a4ad68dd500343afe10a7ba20/spock/specs/history_idioms.spock#L140-L186)
snapshots contain nine models with explicit `invariants = []` settings.
Empty lists are one case covered by the intended shape check. The total
for that category remains unknown. The [draft report](report.md) flags
the missing measurements. Treat blocker combinations, opportunity
estimates and candidate rankings as provisional until the corrected run.
The exact B0 results below are unchanged.

[Hosted run 50715670738](https://github.com/vrai-lang/vrai/actions/runs/50715670738)
used [the CI consumer](https://github.com/vrai-lang/vrai/commit/392db4d66fc10810a1a51df0e70f61785c140d41)
and [the producer](https://github.com/vrai-lang/vrai/tree/cb5005d64a8c1247458fbf22fdc8121d0365fe95/ci/experimental/b0-compare).
Each of the three shards returned 98 current and 88 historical identities.
The [frozen inventory](frozen/50715670738/inventory.json) records the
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
| Combined B1 language surface | 33 (11.2%) | 18 (6.8%) |

The [current B1 candidate table](b1-candidates.md) lists all 33 identities
by number of semantic blocker kinds and shows harmless items separately.

The producer includes B0 in each scenario. Since B0 has no matches here,
the estimated totals also give the additional reach over B0. The
[frozen summary](frozen/50715670738/summary.json) lists matching identities. The combined estimate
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

The [seven original files](frozen/50715670738/) remain byte-identical.
[SHA256SUMS](frozen/50715670738/SHA256SUMS) covers all six original outputs.
The [classifier manifest](frozen/50715670738/classifier.json) covers all 17 producer files,
including the fairness data. See the [shared schema](../census/schema.md)
for the partition and reproduction procedure.
