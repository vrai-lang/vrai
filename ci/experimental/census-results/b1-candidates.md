# Draft B1 candidate cohort for the current snapshot

**Pending a corrected hosted run.** The producer did not implement
`model-header-not-plain` or `setting-invariants-shape`. Their status is
unknown for every row. [The correction](README.md) explains why membership,
blocker counts and ordering may change.

The [hosted census](https://github.com/vrai-lang/vrai/actions/runs/50715670738)
estimates that the combined B1 language surface could cover **33 of 294**
current identities (11.2%). Exact static B0 eligibility remains **0 of 294**.
The [historical snapshot](README.md#estimated-coverage) is separate.

Only `specs/packet_sequence.spock` with model `wrapped` has fewer than six
semantic blocker kinds. Its three include `field-other`, a catch-all for
field types. All 33 candidates share `body-arithmetic-or-compare` and
`body-control`.

## How to read the table

Each row is one `current` identity with `b1-language-surface` set to true
in the [frozen inventory](frozen/50715670738/inventory.json). The two blocker
columns together give every blocker emitted by that
[producer](report.md#measure-and-blocker-definitions).
The count is the number of distinct blocker kinds outside the producer's
[`HARMLESS` set](https://github.com/vrai-lang/vrai/blob/cb5005d64a8c1247458fbf22fdc8121d0365fe95/ci/experimental/b0-compare/census.py#L72-L77).
Ties are ordered by entry path and model.

A blocker kind can require several changes, and one change can address
several kinds. The ordering conveys neither implementation effort nor
certification prospects. Scans include unused members, and completeness
is relative to the catalog.

| Semantic kinds | Entry | Model | Requires semantic support | Harmless |
| ---: | --- | --- | --- | --- |
| 3 | `specs/packet_sequence.spock` | `wrapped` | `body-arithmetic-or-compare`, `body-control`, `field-other` | None |
| 6 | `examples/fp_drift_vs_rational.spock` | `exact_rational_sum` | `body-arithmetic-or-compare`, `body-control`, `body-disjunction-or-implication`, `field-enum-or-named`, `field-int`, `field-other` | None |
| 6 | `examples/fp_drift_vs_rational.spock` | `f16_overflow_nan` | `body-arithmetic-or-compare`, `body-control`, `body-disjunction-or-implication`, `field-enum-or-named`, `field-int`, `field-other` | `setting-expect` |
| 6 | `examples/fp_drift_vs_rational.spock` | `f32_accumulation_drift` | `body-arithmetic-or-compare`, `body-control`, `body-disjunction-or-implication`, `field-enum-or-named`, `field-int`, `field-other` | `setting-expect` |
| 6 | `examples/token_bucket_rational.spock` | `bounded_bucket` | `body-arithmetic-or-compare`, `body-control`, `body-quantifier`, `field-enum-or-named`, `field-int`, `item-const-used` | None |
| 6 | `examples/token_bucket_rational.spock` | `uncapped_burst` | `body-arithmetic-or-compare`, `body-control`, `body-quantifier`, `field-enum-or-named`, `field-int`, `item-const-used` | `setting-expect` |
| 6 | `specs/die_hard.spock` | `die_hard` | `body-arithmetic-or-compare`, `body-control`, `body-quantifier`, `field-other`, `item-free-fn`, `setting-deadlock-checking` | None |
| 6 | `specs/fair_recovery.spock` | `plant` | `body-arithmetic-or-compare`, `body-control`, `body-disjunction-or-implication`, `body-parameterized`, `body-quantifier`, `field-int` | None |
| 6 | `specs/two_phase_handshake.spock` | `mc` | `body-arithmetic-or-compare`, `body-collection-op`, `body-control`, `body-quantifier`, `field-int`, `setting-deadlock-checking` | None |
| 7 | `examples/generic_pipeline.spock` | `calibrated_batch` | `body-arithmetic-or-compare`, `body-collection-op`, `body-control`, `body-quantifier`, `field-int`, `field-seq`, `item-free-fn` | None |
| 7 | `examples/generic_pipeline.spock` | `unclipped_gain` | `body-arithmetic-or-compare`, `body-collection-op`, `body-control`, `body-quantifier`, `field-int`, `field-seq`, `item-free-fn` | `setting-expect` |
| 7 | `specs/hour_clock.spock` | `hc` | `body-arithmetic-or-compare`, `body-collection-op`, `body-control`, `body-parameterized`, `body-quantifier`, `field-other`, `setting-deadlock-checking` | None |
| 7 | `specs/lost_update.spock` | `one_proc` | `body-arithmetic-or-compare`, `body-collection-op`, `body-control`, `body-parameterized`, `body-quantifier`, `item-type`, `setting-constants` | `item-type-unused` |
| 7 | `specs/lost_update.spock` | `two_procs` | `body-arithmetic-or-compare`, `body-collection-op`, `body-control`, `body-parameterized`, `body-quantifier`, `item-type`, `setting-constants` | `item-type-unused` |
| 8 | `examples/fee_split_rational.spock` | `rounding_dust` | `body-arithmetic-or-compare`, `body-collection-op`, `body-control`, `body-parameterized`, `body-quantifier`, `field-enum-or-named`, `field-int`, `item-const-used` | `setting-expect` |
| 8 | `examples/quorum_rational.spock` | `half_quorum_splits` | `body-arithmetic-or-compare`, `body-collection-op`, `body-control`, `body-quantifier`, `field-set`, `item-type`, `setting-constants`, `setting-deadlock-checking` | `setting-expect` |
| 8 | `examples/quorum_rational.spock` | `supermajority_intersects` | `body-arithmetic-or-compare`, `body-collection-op`, `body-control`, `body-quantifier`, `field-set`, `item-type`, `setting-constants`, `setting-deadlock-checking` | None |
| 8 | `specs/tcommit.spock` | `three_rms` | `body-arithmetic-or-compare`, `body-collection-op`, `body-control`, `body-disjunction-or-implication`, `body-parameterized`, `body-quantifier`, `item-type`, `setting-constants` | `item-type-unused` |
| 9 | `examples/order_pipeline.spock` | `unchecked_discount` | `body-arithmetic-or-compare`, `body-collection-op`, `body-control`, `body-parameterized`, `body-quantifier`, `field-enum-or-named`, `field-int`, `item-free-fn`, `item-type` | `setting-expect` |
| 9 | `examples/order_pipeline.spock` | `validated_orders` | `body-arithmetic-or-compare`, `body-collection-op`, `body-control`, `body-parameterized`, `body-quantifier`, `field-enum-or-named`, `field-int`, `item-free-fn`, `item-type` | None |
| 9 | `examples/wait_for_deadlock.spock` | `ordered_locks` | `body-arithmetic-or-compare`, `body-collection-op`, `body-control`, `body-disjunction-or-implication`, `body-parameterized`, `body-quantifier`, `field-map`, `item-type`, `setting-constants` | None |
| 9 | `examples/wait_for_deadlock.spock` | `unordered_locks` | `body-arithmetic-or-compare`, `body-collection-op`, `body-control`, `body-disjunction-or-implication`, `body-parameterized`, `body-quantifier`, `field-map`, `item-type`, `setting-constants` | `setting-expect` |
| 9 | `specs/asynch_interface.spock` | `three_data` | `body-arithmetic-or-compare`, `body-collection-op`, `body-control`, `body-quantifier`, `field-enum-or-named`, `field-other`, `item-type`, `setting-constants`, `setting-deadlock-checking` | None |
| 9 | `specs/kvstore.spock` | `three_keys` | `body-arithmetic-or-compare`, `body-collection-op`, `body-control`, `body-parameterized`, `body-quantifier`, `item-free-fn`, `item-type`, `setting-constants`, `setting-deadlock-checking` | None |
| 10 | `specs/channel.spock` | `three_data` | `body-arithmetic-or-compare`, `body-collection-op`, `body-control`, `body-parameterized`, `body-quantifier`, `field-enum-or-named`, `field-other`, `item-type`, `setting-constants`, `setting-deadlock-checking` | None |
| 10 | `specs/least_circular_substring.spock` | `medium` | `body-arithmetic-or-compare`, `body-collection-op`, `body-control`, `body-disjunction-or-implication`, `body-quantifier`, `item-const-used`, `item-free-fn`, `item-type`, `setting-constants`, `setting-deadlock-checking` | `item-type-unused` |
| 10 | `specs/least_circular_substring.spock` | `small` | `body-arithmetic-or-compare`, `body-collection-op`, `body-control`, `body-disjunction-or-implication`, `body-quantifier`, `item-const-used`, `item-free-fn`, `item-type`, `setting-constants`, `setting-deadlock-checking` | `item-type-unused` |
| 11 | `specs/hanoi.spock` | `five_disks` | `body-arithmetic-or-compare`, `body-collection-op`, `body-control`, `body-disjunction-or-implication`, `body-parameterized`, `body-quantifier`, `field-map`, `item-const-used`, `item-type`, `setting-constants`, `setting-deadlock-checking` | None |
| 11 | `specs/hanoi.spock` | `three_disks` | `body-arithmetic-or-compare`, `body-collection-op`, `body-control`, `body-disjunction-or-implication`, `body-parameterized`, `body-quantifier`, `field-map`, `item-const-used`, `item-type`, `setting-constants`, `setting-deadlock-checking` | None |
| 11 | `specs/history_read_index.spock` | `flat` | `body-arithmetic-or-compare`, `body-collection-op`, `body-control`, `body-disjunction-or-implication`, `body-parameterized`, `body-quantifier`, `field-enum-or-named`, `field-int`, `field-seq`, `field-set`, `item-type` | None |
| 12 | `specs/key_value_store.spock` | `small` | `body-arithmetic-or-compare`, `body-collection-op`, `body-control`, `body-disjunction-or-implication`, `body-parameterized`, `body-quantifier`, `field-map`, `field-set`, `item-free-fn`, `item-type`, `setting-constants`, `setting-deadlock-checking` | None |
| 12 | `specs/missionaries_and_cannibals.spock` | `three_each` | `body-arithmetic-or-compare`, `body-collection-op`, `body-control`, `body-parameterized`, `body-quantifier`, `field-enum-or-named`, `field-map`, `item-const-used`, `item-free-fn`, `item-type`, `setting-constants`, `setting-deadlock-checking` | None |
| 12 | `specs/spanning.spock` | `mc` | `body-arithmetic-or-compare`, `body-collection-op`, `body-control`, `body-disjunction-or-implication`, `body-parameterized`, `body-quantifier`, `field-map`, `field-set`, `item-const-used`, `item-type`, `setting-constants`, `setting-deadlock-checking` | None |
