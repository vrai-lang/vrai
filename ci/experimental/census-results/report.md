# Draft experimental fragment census

[Hosted run 50726205396](frozen/50726205396/report.md) adds the missing
spec and refinement settings. See the [exact comparison and shard receipts](spec-refines.md).
The historical strict-admission fairness count is unavailable because
only the current snapshot has that data.

This census measures static eligibility and estimated opportunities.
The [Rust IR inspection](b1-opportunities.md#measured-rust-ir-for-the-16-capture-exclusions)
measures the #608 order condition separately. Neither issues certificates.

Producer commit c0281b60f2d649c10cdde29a34c16084d08becf1

Estimates include B0. Additional matches are measured against exact B0.
Scenarios overlap. Their counts cannot be added.

The producer treats the following blockers as harmless.

    item-const-unused, item-type-unused, record-derive, setting-expect

## current (294)

### Exact eligibility

| Measure | Match | No match | Unknown |
| --- | ---: | ---: | ---: |
| b0 | 0 | 294 | 0 |

### Estimated opportunities

| Extension set | Estimated total | Additional over B0 |
| --- | ---: | ---: |
| b0-minus-harmless | 0 | 0 |
| b0-plus-deadlock | 0 | 0 |
| b0-plus-enum-fields | 0 | 0 |
| b0-plus-fairness | 0 | 0 |
| b0-plus-int-fields | 0 | 0 |
| b0-plus-quantification | 0 | 0 |
| b1-language-surface | 27 | 27 |

### Overlapping blockers

| Blocker | Count |
| --- | ---: |
| body-control | 286 |
| body-arithmetic-or-compare | 285 |
| body-quantifier | 280 |
| item-type | 244 |
| setting-constants | 240 |
| body-collection-op | 232 |
| body-parameterized | 225 |
| body-disjunction-or-implication | 190 |
| item-const-used | 181 |
| setting-deadlock-checking | 175 |
| item-free-fn | 144 |
| field-map | 136 |
| field-enum-or-named | 121 |
| setting-temporal-properties | 110 |
| fairness-strict-admission | 104 |
| setting-assumptions | 97 |
| multi-file-or-based | 94 |
| setting-invariants-absent | 91 |
| field-int | 83 |
| item-spec | 80 |
| setting-fairness | 71 |
| field-set | 60 |
| item-type-unused | 60 |
| item-other | 55 |
| model-header-not-plain | 55 |
| setting-no-model-entries | 55 |
| field-seq | 52 |
| setting-spec | 48 |
| setting-step-properties | 48 |
| setting-expect | 46 |
| item-use | 43 |
| field-other | 40 |
| setting-constraints | 37 |
| field-option | 33 |
| setting-refinement | 33 |
| setting-terminal | 19 |
| setting-symmetry | 16 |
| setting-inductive | 12 |
| setting-invariants-shape | 9 |
| setting-rankings | 4 |
| setting-hidden | 2 |
| setting-log | 1 |
| setting-step-constraints | 1 |
| item-const-unused | 0 |
| item-enum | 0 |
| item-trait | 0 |
| other-body-form | 0 |
| record-derive | 0 |
| setting-extra-settings | 0 |
| unparsed-file | 0 |

| Exact blocker set | Count |
| --- | ---: |
| body-arithmetic-or-compare, body-collection-op, body-control, body-disjunction-or-implication, body-parameterized, body-quantifier, fairness-strict-admission, field-map, field-seq, item-spec, item-type, setting-constants, setting-constraints, setting-deadlock-checking, setting-no-model-entries, setting-spec, setting-temporal-properties | 7 |
| body-arithmetic-or-compare, body-collection-op, body-control, body-disjunction-or-implication, body-parameterized, body-quantifier, fairness-strict-admission, field-enum-or-named, field-map, field-option, item-spec, item-type, setting-constants, setting-invariants-absent, setting-no-model-entries, setting-spec, setting-temporal-properties | 5 |
| body-arithmetic-or-compare, body-collection-op, body-control, body-disjunction-or-implication, body-parameterized, body-quantifier, field-int, field-map, field-seq, field-set, item-const-used, item-free-fn, item-other, item-type, item-type-unused, setting-assumptions, setting-constants, setting-deadlock-checking | 4 |
| body-arithmetic-or-compare, body-collection-op, body-control, body-parameterized, body-quantifier, fairness-strict-admission, item-const-used, item-other, item-type, item-type-unused, setting-constants, setting-deadlock-checking, setting-fairness, setting-temporal-properties | 4 |
| body-arithmetic-or-compare, body-control, body-disjunction-or-implication, body-parameterized, body-quantifier, field-enum-or-named, field-int, item-const-used, item-type, model-header-not-plain, multi-file-or-based, setting-constants, setting-expect, setting-step-properties | 4 |
| body-arithmetic-or-compare, body-collection-op, body-control, body-disjunction-or-implication, body-parameterized, body-quantifier, fairness-strict-admission, field-enum-or-named, field-int, field-seq, item-const-used, item-free-fn, item-type, model-header-not-plain, multi-file-or-based, setting-constants, setting-fairness, setting-step-properties, setting-temporal-properties | 3 |
| body-arithmetic-or-compare, body-collection-op, body-control, body-disjunction-or-implication, body-parameterized, body-quantifier, fairness-strict-admission, field-enum-or-named, field-map, field-option, item-spec, item-type, setting-constants, setting-no-model-entries, setting-spec | 3 |
| body-arithmetic-or-compare, body-collection-op, body-control, body-disjunction-or-implication, body-parameterized, body-quantifier, fairness-strict-admission, field-enum-or-named, field-map, field-set, item-const-used, item-free-fn, item-other, item-type, item-type-unused, setting-assumptions, setting-constants, setting-deadlock-checking, setting-fairness | 3 |
| body-arithmetic-or-compare, body-collection-op, body-control, body-disjunction-or-implication, body-parameterized, body-quantifier, fairness-strict-admission, field-enum-or-named, field-map, item-const-used, item-free-fn, item-other, item-spec, item-type, item-use, multi-file-or-based, setting-assumptions, setting-constants, setting-constraints, setting-inductive, setting-no-model-entries, setting-rankings, setting-refinement, setting-spec, setting-temporal-properties | 3 |
| body-arithmetic-or-compare, body-collection-op, body-control, body-disjunction-or-implication, body-parameterized, body-quantifier, item-const-used, item-spec, item-type, item-type-unused, item-use, multi-file-or-based, setting-constants | 3 |
| body-arithmetic-or-compare, body-collection-op, body-control, body-parameterized, body-quantifier, fairness-strict-admission, field-other, item-const-used, item-free-fn, setting-assumptions, setting-constants, setting-deadlock-checking, setting-fairness, setting-invariants-absent, setting-step-properties, setting-temporal-properties | 3 |
| body-arithmetic-or-compare, body-control, body-disjunction-or-implication, body-parameterized, body-quantifier, field-enum-or-named, field-int, item-const-used, item-type, model-header-not-plain, multi-file-or-based, setting-constants, setting-expect, setting-invariants-shape, setting-step-properties, setting-temporal-properties | 3 |
| body-arithmetic-or-compare, body-control, body-disjunction-or-implication, body-quantifier, field-enum-or-named, item-type, model-header-not-plain, multi-file-or-based, setting-constants, setting-expect, setting-invariants-absent, setting-temporal-properties | 3 |
| body-arithmetic-or-compare, body-collection-op, body-control, body-disjunction-or-implication, body-parameterized, body-quantifier, fairness-strict-admission, field-enum-or-named, field-int, field-map, field-option, field-set, item-const-used, item-free-fn, item-type, setting-assumptions, setting-constants, setting-deadlock-checking, setting-fairness, setting-step-properties, setting-symmetry | 2 |
| body-arithmetic-or-compare, body-collection-op, body-control, body-disjunction-or-implication, body-parameterized, body-quantifier, fairness-strict-admission, field-enum-or-named, field-int, field-map, item-const-used, item-free-fn, item-type, setting-assumptions, setting-constants, setting-constraints, setting-fairness, setting-temporal-properties | 2 |
| body-arithmetic-or-compare, body-collection-op, body-control, body-disjunction-or-implication, body-parameterized, body-quantifier, fairness-strict-admission, field-enum-or-named, field-int, field-map, item-const-used, item-free-fn, item-type, setting-constants, setting-fairness, setting-temporal-properties | 2 |
| body-arithmetic-or-compare, body-collection-op, body-control, body-disjunction-or-implication, body-parameterized, body-quantifier, fairness-strict-admission, field-enum-or-named, field-map, field-set, item-const-used, item-free-fn, item-other, item-type, item-type-unused, setting-assumptions, setting-constants, setting-deadlock-checking, setting-fairness, setting-temporal-properties | 2 |
| body-arithmetic-or-compare, body-collection-op, body-control, body-disjunction-or-implication, body-parameterized, body-quantifier, field-enum-or-named, field-int, field-map, field-option, item-const-used, item-free-fn, item-type, item-type-unused, setting-constants, setting-constraints, setting-deadlock-checking, setting-symmetry | 2 |
| body-arithmetic-or-compare, body-collection-op, body-control, body-disjunction-or-implication, body-parameterized, body-quantifier, field-enum-or-named, field-int, field-seq, item-const-used, item-free-fn, item-type, model-header-not-plain, multi-file-or-based, setting-constants, setting-deadlock-checking, setting-expect, setting-invariants-absent, setting-step-properties, setting-terminal | 2 |
| body-arithmetic-or-compare, body-collection-op, body-control, body-disjunction-or-implication, body-parameterized, body-quantifier, field-enum-or-named, field-int, field-seq, item-const-used, item-free-fn, item-type, model-header-not-plain, multi-file-or-based, setting-constants, setting-deadlock-checking, setting-expect, setting-terminal | 2 |
| body-arithmetic-or-compare, body-collection-op, body-control, body-disjunction-or-implication, body-parameterized, body-quantifier, field-enum-or-named, field-int, field-seq, item-const-used, item-free-fn, item-type, model-header-not-plain, multi-file-or-based, setting-constants, setting-step-properties | 2 |
| body-arithmetic-or-compare, body-collection-op, body-control, body-disjunction-or-implication, body-parameterized, body-quantifier, field-enum-or-named, field-map, field-option, field-set, item-const-used, item-free-fn, item-spec, item-type, item-use, multi-file-or-based, setting-assumptions, setting-constants, setting-deadlock-checking, setting-refinement | 2 |
| body-arithmetic-or-compare, body-collection-op, body-control, body-disjunction-or-implication, body-parameterized, body-quantifier, field-enum-or-named, field-map, field-option, field-set, item-const-used, item-free-fn, item-type, setting-assumptions, setting-constants, setting-deadlock-checking | 2 |
| body-arithmetic-or-compare, body-collection-op, body-control, body-disjunction-or-implication, body-parameterized, body-quantifier, field-int, item-other, setting-step-properties | 2 |
| body-arithmetic-or-compare, body-collection-op, body-control, body-disjunction-or-implication, body-parameterized, body-quantifier, field-map, field-other, field-seq, field-set, item-const-used, item-other, item-spec, item-type, item-use, model-header-not-plain, multi-file-or-based, setting-constants, setting-deadlock-checking | 2 |
| body-arithmetic-or-compare, body-collection-op, body-control, body-disjunction-or-implication, body-parameterized, body-quantifier, field-map, item-const-used, item-free-fn, item-type, setting-assumptions, setting-constants, setting-deadlock-checking | 2 |
| body-arithmetic-or-compare, body-collection-op, body-control, body-disjunction-or-implication, body-parameterized, body-quantifier, field-map, item-const-used, item-type, setting-constants, setting-deadlock-checking | 2 |
| body-arithmetic-or-compare, body-collection-op, body-control, body-disjunction-or-implication, body-parameterized, body-quantifier, item-free-fn, item-spec, item-type, item-type-unused, item-use, multi-file-or-based, setting-invariants-absent, setting-refinement | 2 |
| body-arithmetic-or-compare, body-collection-op, body-control, body-disjunction-or-implication, body-parameterized, body-quantifier, item-type, model-header-not-plain, multi-file-or-based, setting-deadlock-checking, setting-expect, setting-terminal | 2 |
| body-arithmetic-or-compare, body-collection-op, body-control, body-disjunction-or-implication, body-quantifier, item-const-used, item-free-fn, item-type, item-type-unused, setting-constants, setting-deadlock-checking | 2 |
| body-arithmetic-or-compare, body-collection-op, body-control, body-parameterized, body-quantifier, field-enum-or-named, field-map, field-option, field-other, field-seq, field-set, item-const-used, item-free-fn, item-other, item-type, setting-assumptions, setting-constants, setting-deadlock-checking, setting-symmetry | 2 |
| body-arithmetic-or-compare, body-collection-op, body-control, body-parameterized, body-quantifier, field-int, field-map, field-seq, item-other, item-type, setting-constants, setting-deadlock-checking, setting-invariants-absent | 2 |
| body-arithmetic-or-compare, body-collection-op, body-control, body-parameterized, body-quantifier, field-map, field-other, item-other, item-type, setting-constants, setting-invariants-absent | 2 |
| body-arithmetic-or-compare, body-collection-op, body-control, body-parameterized, body-quantifier, item-type, item-type-unused, setting-constants | 2 |
| body-arithmetic-or-compare, body-collection-op, body-control, body-quantifier, field-enum-or-named, item-const-used, item-type, model-header-not-plain, multi-file-or-based, setting-constants, setting-expect, setting-invariants-absent, setting-temporal-properties | 2 |
| body-arithmetic-or-compare, body-control, body-disjunction-or-implication, body-parameterized, body-quantifier, field-enum-or-named, field-int, item-const-used, item-type, model-header-not-plain, multi-file-or-based, setting-constants, setting-expect, setting-invariants-shape, setting-step-properties | 2 |
| body-arithmetic-or-compare, body-control, body-disjunction-or-implication, body-parameterized, body-quantifier, field-enum-or-named, field-int, item-const-used, item-type, model-header-not-plain, multi-file-or-based, setting-constants, setting-invariants-shape, setting-step-properties | 2 |
| body-arithmetic-or-compare, body-control, body-disjunction-or-implication, body-parameterized, body-quantifier, field-enum-or-named, field-int, item-const-used, item-type, model-header-not-plain, multi-file-or-based, setting-constants, setting-invariants-shape, setting-step-properties, setting-temporal-properties | 2 |
| body-arithmetic-or-compare, body-control, body-disjunction-or-implication, body-parameterized, body-quantifier, item-type, item-type-unused, model-header-not-plain, multi-file-or-based, setting-deadlock-checking, setting-expect, setting-step-properties, setting-terminal | 2 |
| body-arithmetic-or-compare, body-control, body-disjunction-or-implication, body-quantifier, field-enum-or-named, item-type, setting-constants, setting-invariants-absent, setting-temporal-properties | 2 |
| body-arithmetic-or-compare, body-control, body-disjunction-or-implication, body-quantifier, item-type-unused, model-header-not-plain, multi-file-or-based, setting-deadlock-checking, setting-expect, setting-invariants-absent, setting-temporal-properties | 2 |
| body-arithmetic-or-compare, body-control, body-disjunction-or-implication, body-quantifier, item-type-unused, setting-deadlock-checking, setting-invariants-absent, setting-temporal-properties | 2 |
| body-arithmetic-or-compare, body-control, body-disjunction-or-implication, field-enum-or-named, field-int, field-other, setting-expect | 2 |
| body-arithmetic-or-compare, body-control, body-quantifier, fairness-strict-admission, field-enum-or-named, item-const-used, item-type, setting-assumptions, setting-constants, setting-deadlock-checking, setting-fairness, setting-invariants-absent, setting-temporal-properties | 2 |
| item-const-used, item-free-fn, item-type, setting-assumptions, setting-constants, setting-deadlock-checking, setting-invariants-absent, setting-no-model-entries | 2 |
| item-const-used, item-free-fn, setting-assumptions, setting-constants, setting-deadlock-checking, setting-invariants-absent, setting-no-model-entries | 2 |
| body-arithmetic-or-compare, body-collection-op, body-control, body-disjunction-or-implication, body-parameterized, body-quantifier, fairness-strict-admission, field-enum-or-named, field-int, field-map, item-const-used, item-free-fn, item-type, setting-assumptions, setting-constants, setting-constraints, setting-fairness | 1 |
| body-arithmetic-or-compare, body-collection-op, body-control, body-disjunction-or-implication, body-parameterized, body-quantifier, fairness-strict-admission, field-enum-or-named, field-int, field-map, item-const-used, item-free-fn, item-type, setting-constants, setting-deadlock-checking, setting-fairness, setting-step-properties, setting-temporal-properties | 1 |
| body-arithmetic-or-compare, body-collection-op, body-control, body-disjunction-or-implication, body-parameterized, body-quantifier, fairness-strict-admission, field-enum-or-named, field-int, field-seq, item-const-used, item-free-fn, item-type, setting-constants, setting-fairness, setting-step-properties, setting-temporal-properties | 1 |
| body-arithmetic-or-compare, body-collection-op, body-control, body-disjunction-or-implication, body-parameterized, body-quantifier, fairness-strict-admission, field-enum-or-named, field-map, field-option, field-set, item-free-fn, item-type, item-type-unused, setting-constants, setting-deadlock-checking, setting-fairness, setting-invariants-absent, setting-temporal-properties | 1 |
| body-arithmetic-or-compare, body-collection-op, body-control, body-disjunction-or-implication, body-parameterized, body-quantifier, fairness-strict-admission, field-enum-or-named, field-map, field-option, item-spec, item-type, setting-constants, setting-invariants-absent, setting-no-model-entries, setting-spec | 1 |
| body-arithmetic-or-compare, body-collection-op, body-control, body-disjunction-or-implication, body-parameterized, body-quantifier, fairness-strict-admission, field-enum-or-named, field-map, field-option, item-spec, item-type, setting-constants, setting-no-model-entries, setting-spec, setting-step-properties, setting-temporal-properties | 1 |
| body-arithmetic-or-compare, body-collection-op, body-control, body-disjunction-or-implication, body-parameterized, body-quantifier, fairness-strict-admission, field-enum-or-named, field-map, field-option, item-spec, item-type, setting-constants, setting-no-model-entries, setting-spec, setting-temporal-properties | 1 |
| body-arithmetic-or-compare, body-collection-op, body-control, body-disjunction-or-implication, body-parameterized, body-quantifier, fairness-strict-admission, field-enum-or-named, field-map, field-option, item-type, setting-constants, setting-fairness | 1 |
| body-arithmetic-or-compare, body-collection-op, body-control, body-disjunction-or-implication, body-parameterized, body-quantifier, fairness-strict-admission, field-enum-or-named, field-map, item-const-used, item-free-fn, item-other, item-spec, item-type, item-use, model-header-not-plain, multi-file-or-based, setting-assumptions, setting-constants, setting-constraints, setting-inductive, setting-no-model-entries, setting-rankings, setting-refinement, setting-spec, setting-temporal-properties | 1 |
| body-arithmetic-or-compare, body-collection-op, body-control, body-disjunction-or-implication, body-parameterized, body-quantifier, fairness-strict-admission, field-enum-or-named, field-map, item-const-used, item-free-fn, item-other, item-spec, item-type, item-use, multi-file-or-based, setting-assumptions, setting-constants, setting-constraints, setting-inductive, setting-no-model-entries, setting-spec | 1 |
| body-arithmetic-or-compare, body-collection-op, body-control, body-disjunction-or-implication, body-parameterized, body-quantifier, fairness-strict-admission, field-enum-or-named, field-map, item-const-used, item-free-fn, item-other, item-spec, item-type, item-use, multi-file-or-based, setting-assumptions, setting-constants, setting-fairness, setting-refinement, setting-temporal-properties | 1 |
| body-arithmetic-or-compare, body-collection-op, body-control, body-disjunction-or-implication, body-parameterized, body-quantifier, fairness-strict-admission, field-enum-or-named, field-map, item-const-used, item-free-fn, item-other, item-type, item-type-unused, setting-constants, setting-constraints, setting-deadlock-checking, setting-fairness, setting-temporal-properties | 1 |
| body-arithmetic-or-compare, body-collection-op, body-control, body-disjunction-or-implication, body-parameterized, body-quantifier, fairness-strict-admission, field-enum-or-named, field-map, item-const-used, item-type, setting-constants, setting-deadlock-checking, setting-fairness | 1 |
| body-arithmetic-or-compare, body-collection-op, body-control, body-disjunction-or-implication, body-parameterized, body-quantifier, fairness-strict-admission, field-int, field-map, item-const-used, item-free-fn, item-type, setting-assumptions, setting-constants, setting-deadlock-checking, setting-fairness, setting-temporal-properties | 1 |
| body-arithmetic-or-compare, body-collection-op, body-control, body-disjunction-or-implication, body-parameterized, body-quantifier, fairness-strict-admission, field-map, field-other, field-seq, field-set, item-const-used, item-other, item-spec, item-type, item-use, model-header-not-plain, multi-file-or-based, setting-constants, setting-deadlock-checking, setting-fairness, setting-refinement | 1 |
| body-arithmetic-or-compare, body-collection-op, body-control, body-disjunction-or-implication, body-parameterized, body-quantifier, fairness-strict-admission, field-map, field-other, field-seq, item-const-used, item-free-fn, item-other, item-spec, item-type, item-use, multi-file-or-based, setting-assumptions, setting-constants, setting-deadlock-checking, setting-fairness, setting-invariants-absent, setting-refinement | 1 |
| body-arithmetic-or-compare, body-collection-op, body-control, body-disjunction-or-implication, body-parameterized, body-quantifier, fairness-strict-admission, field-map, field-other, item-const-used, item-free-fn, item-type, setting-assumptions, setting-constants, setting-deadlock-checking, setting-fairness, setting-invariants-absent, setting-temporal-properties | 1 |
| body-arithmetic-or-compare, body-collection-op, body-control, body-disjunction-or-implication, body-parameterized, body-quantifier, fairness-strict-admission, field-map, field-other, item-free-fn, item-other, item-spec, item-type, setting-constants, setting-deadlock-checking, setting-invariants-absent, setting-no-model-entries, setting-spec, setting-temporal-properties | 1 |
| body-arithmetic-or-compare, body-collection-op, body-control, body-disjunction-or-implication, body-parameterized, body-quantifier, fairness-strict-admission, field-map, field-seq, item-const-used, item-free-fn, item-type, setting-assumptions, setting-constants, setting-deadlock-checking, setting-fairness, setting-temporal-properties | 1 |
| body-arithmetic-or-compare, body-collection-op, body-control, body-disjunction-or-implication, body-parameterized, body-quantifier, fairness-strict-admission, field-map, field-set, item-const-used, item-free-fn, item-type, setting-assumptions, setting-constants, setting-fairness, setting-temporal-properties | 1 |
| body-arithmetic-or-compare, body-collection-op, body-control, body-disjunction-or-implication, body-parameterized, body-quantifier, fairness-strict-admission, field-map, item-const-used, item-free-fn, item-other, item-spec, item-type, item-use, multi-file-or-based, setting-assumptions, setting-constants, setting-constraints, setting-deadlock-checking, setting-fairness, setting-invariants-absent, setting-refinement | 1 |
| body-arithmetic-or-compare, body-collection-op, body-control, body-disjunction-or-implication, body-parameterized, body-quantifier, fairness-strict-admission, field-map, item-const-used, item-free-fn, item-other, item-spec, item-type, item-use, multi-file-or-based, setting-assumptions, setting-constants, setting-constraints, setting-fairness, setting-refinement | 1 |
| body-arithmetic-or-compare, body-collection-op, body-control, body-disjunction-or-implication, body-parameterized, body-quantifier, fairness-strict-admission, field-map, item-const-used, item-free-fn, item-other, item-type, setting-assumptions, setting-constants, setting-constraints, setting-fairness, setting-temporal-properties | 1 |
| body-arithmetic-or-compare, body-collection-op, body-control, body-disjunction-or-implication, body-parameterized, body-quantifier, fairness-strict-admission, field-map, item-const-used, item-free-fn, item-type, setting-assumptions, setting-constants, setting-fairness, setting-temporal-properties | 1 |
| body-arithmetic-or-compare, body-collection-op, body-control, body-disjunction-or-implication, body-parameterized, body-quantifier, fairness-strict-admission, field-map, item-free-fn, item-type, setting-assumptions, setting-constants, setting-constraints, setting-deadlock-checking, setting-fairness, setting-step-constraints, setting-temporal-properties | 1 |
| body-arithmetic-or-compare, body-collection-op, body-control, body-disjunction-or-implication, body-parameterized, body-quantifier, fairness-strict-admission, field-map, item-free-fn, item-type, setting-constants, setting-constraints, setting-deadlock-checking, setting-fairness, setting-temporal-properties | 1 |
| body-arithmetic-or-compare, body-collection-op, body-control, body-disjunction-or-implication, body-parameterized, body-quantifier, fairness-strict-admission, field-seq, field-set, item-const-used, item-type, setting-constants, setting-deadlock-checking, setting-fairness, setting-temporal-properties | 1 |
| body-arithmetic-or-compare, body-collection-op, body-control, body-disjunction-or-implication, body-parameterized, body-quantifier, fairness-strict-admission, item-const-used, item-other, item-type, item-type-unused, setting-constants, setting-deadlock-checking, setting-fairness, setting-temporal-properties | 1 |
| body-arithmetic-or-compare, body-collection-op, body-control, body-disjunction-or-implication, body-parameterized, body-quantifier, field-enum-or-named, field-int, field-seq, field-set, item-type, setting-invariants-absent | 1 |
| body-arithmetic-or-compare, body-collection-op, body-control, body-disjunction-or-implication, body-parameterized, body-quantifier, field-enum-or-named, field-int, field-seq, item-const-used, item-free-fn, item-type, setting-assumptions, setting-inductive, setting-step-properties | 1 |
| body-arithmetic-or-compare, body-collection-op, body-control, body-disjunction-or-implication, body-parameterized, body-quantifier, field-enum-or-named, field-int, field-seq, item-const-used, item-free-fn, item-type, setting-constants, setting-deadlock-checking, setting-invariants-absent, setting-terminal | 1 |
| body-arithmetic-or-compare, body-collection-op, body-control, body-disjunction-or-implication, body-parameterized, body-quantifier, field-enum-or-named, field-int, field-seq, item-const-used, item-free-fn, item-type, setting-constants, setting-step-properties | 1 |
| body-arithmetic-or-compare, body-collection-op, body-control, body-disjunction-or-implication, body-parameterized, body-quantifier, field-enum-or-named, field-map, field-option, field-other, field-set, item-const-used, item-free-fn, item-type, setting-assumptions, setting-constants, setting-deadlock-checking | 1 |
| body-arithmetic-or-compare, body-collection-op, body-control, body-disjunction-or-implication, body-parameterized, body-quantifier, field-enum-or-named, field-map, field-option, field-seq, item-const-used, item-free-fn, item-type, setting-assumptions, setting-constants, setting-deadlock-checking | 1 |
| body-arithmetic-or-compare, body-collection-op, body-control, body-disjunction-or-implication, body-parameterized, body-quantifier, field-enum-or-named, field-map, field-option, field-set, item-const-used, item-free-fn, item-spec, item-type, item-use, multi-file-or-based, setting-assumptions, setting-constants, setting-deadlock-checking, setting-refinement, setting-symmetry | 1 |
| body-arithmetic-or-compare, body-collection-op, body-control, body-disjunction-or-implication, body-parameterized, body-quantifier, field-enum-or-named, field-map, field-option, field-set, item-const-used, item-type, setting-assumptions, setting-constants, setting-deadlock-checking | 1 |
| body-arithmetic-or-compare, body-collection-op, body-control, body-disjunction-or-implication, body-parameterized, body-quantifier, field-enum-or-named, field-map, field-option, field-set, item-free-fn, item-type, item-type-unused, setting-constants, setting-deadlock-checking, setting-symmetry | 1 |
| body-arithmetic-or-compare, body-collection-op, body-control, body-disjunction-or-implication, body-parameterized, body-quantifier, field-enum-or-named, field-map, field-option, field-set, item-spec, item-type, item-use, multi-file-or-based, setting-constants, setting-deadlock-checking, setting-refinement, setting-symmetry | 1 |
| body-arithmetic-or-compare, body-collection-op, body-control, body-disjunction-or-implication, body-parameterized, body-quantifier, field-enum-or-named, field-map, field-other, item-free-fn, item-spec, item-type, item-type-unused, item-use, multi-file-or-based, setting-deadlock-checking, setting-inductive, setting-refinement | 1 |
| body-arithmetic-or-compare, body-collection-op, body-control, body-disjunction-or-implication, body-parameterized, body-quantifier, field-enum-or-named, field-map, item-const-used, item-free-fn, item-other, item-spec, item-type, item-use, multi-file-or-based, setting-assumptions, setting-constants | 1 |
| body-arithmetic-or-compare, body-collection-op, body-control, body-disjunction-or-implication, body-parameterized, body-quantifier, field-enum-or-named, field-map, item-const-used, item-free-fn, item-other, item-type, setting-assumptions, setting-constants, setting-deadlock-checking | 1 |
| body-arithmetic-or-compare, body-collection-op, body-control, body-disjunction-or-implication, body-parameterized, body-quantifier, field-enum-or-named, field-seq, item-const-used, item-free-fn, item-spec, item-type, item-use, multi-file-or-based, setting-assumptions, setting-constants, setting-deadlock-checking, setting-refinement, setting-step-properties, setting-symmetry | 1 |
| body-arithmetic-or-compare, body-collection-op, body-control, body-disjunction-or-implication, body-parameterized, body-quantifier, field-int, field-map, field-option, item-const-used, item-free-fn, item-type, setting-assumptions, setting-constants | 1 |
| body-arithmetic-or-compare, body-collection-op, body-control, body-disjunction-or-implication, body-parameterized, body-quantifier, field-int, field-map, field-other, item-const-used, item-spec, item-type, item-type-unused, item-use, multi-file-or-based, setting-assumptions, setting-constants, setting-deadlock-checking, setting-refinement | 1 |
| body-arithmetic-or-compare, body-collection-op, body-control, body-disjunction-or-implication, body-parameterized, body-quantifier, field-int, field-map, item-const-used, item-type, model-header-not-plain, multi-file-or-based, setting-constants, setting-expect, setting-invariants-absent, setting-step-properties | 1 |
| body-arithmetic-or-compare, body-collection-op, body-control, body-disjunction-or-implication, body-parameterized, body-quantifier, field-int, field-map, item-const-used, item-type, setting-constants, setting-invariants-absent, setting-step-properties | 1 |
| body-arithmetic-or-compare, body-collection-op, body-control, body-disjunction-or-implication, body-parameterized, body-quantifier, field-map, field-option, field-set, item-spec, item-type, item-use, multi-file-or-based, setting-constants, setting-deadlock-checking, setting-no-model-entries, setting-refinement, setting-spec, setting-symmetry | 1 |
| body-arithmetic-or-compare, body-collection-op, body-control, body-disjunction-or-implication, body-parameterized, body-quantifier, field-map, field-option, field-set, item-spec, item-type, setting-constants, setting-deadlock-checking, setting-no-model-entries, setting-spec, setting-symmetry | 1 |
| body-arithmetic-or-compare, body-collection-op, body-control, body-disjunction-or-implication, body-parameterized, body-quantifier, field-map, field-other, field-seq, field-set, item-const-used, item-other, item-spec, item-type, item-use, multi-file-or-based, setting-constants, setting-deadlock-checking | 1 |
| body-arithmetic-or-compare, body-collection-op, body-control, body-disjunction-or-implication, body-parameterized, body-quantifier, field-map, field-other, field-seq, item-const-used, item-free-fn, item-other, item-spec, item-type, item-use, multi-file-or-based, setting-assumptions, setting-constants, setting-deadlock-checking, setting-refinement | 1 |
| body-arithmetic-or-compare, body-collection-op, body-control, body-disjunction-or-implication, body-parameterized, body-quantifier, field-map, field-other, item-free-fn, item-other, item-spec, item-type, setting-constants, setting-deadlock-checking, setting-invariants-absent, setting-no-model-entries, setting-spec | 1 |
| body-arithmetic-or-compare, body-collection-op, body-control, body-disjunction-or-implication, body-parameterized, body-quantifier, field-map, field-seq, item-spec, item-type, setting-constants, setting-constraints, setting-deadlock-checking, setting-no-model-entries, setting-spec, setting-temporal-properties | 1 |
| body-arithmetic-or-compare, body-collection-op, body-control, body-disjunction-or-implication, body-parameterized, body-quantifier, field-map, field-set, item-const-used, item-free-fn, item-other, item-type, setting-assumptions, setting-constants, setting-constraints, setting-deadlock-checking | 1 |
| body-arithmetic-or-compare, body-collection-op, body-control, body-disjunction-or-implication, body-parameterized, body-quantifier, field-map, field-set, item-const-used, item-free-fn, item-type, setting-assumptions, setting-constants, setting-constraints, setting-deadlock-checking | 1 |
| body-arithmetic-or-compare, body-collection-op, body-control, body-disjunction-or-implication, body-parameterized, body-quantifier, field-map, field-set, item-const-used, item-other, item-type, setting-assumptions, setting-constants, setting-deadlock-checking, setting-invariants-absent | 1 |
| body-arithmetic-or-compare, body-collection-op, body-control, body-disjunction-or-implication, body-parameterized, body-quantifier, field-map, field-set, item-const-used, item-type, setting-constants, setting-deadlock-checking | 1 |
| body-arithmetic-or-compare, body-collection-op, body-control, body-disjunction-or-implication, body-parameterized, body-quantifier, field-map, field-set, item-free-fn, item-type, setting-constants, setting-deadlock-checking | 1 |
| body-arithmetic-or-compare, body-collection-op, body-control, body-disjunction-or-implication, body-parameterized, body-quantifier, field-map, field-set, item-free-fn, item-type, setting-constants, setting-deadlock-checking, setting-symmetry | 1 |
| body-arithmetic-or-compare, body-collection-op, body-control, body-disjunction-or-implication, body-parameterized, body-quantifier, field-map, item-const-used, item-free-fn, item-other, item-spec, item-type, item-use, multi-file-or-based, setting-constants, setting-invariants-absent, setting-log | 1 |
| body-arithmetic-or-compare, body-collection-op, body-control, body-disjunction-or-implication, body-parameterized, body-quantifier, field-map, item-const-used, item-free-fn, item-spec, item-type, item-use, multi-file-or-based, setting-assumptions, setting-constants, setting-no-model-entries, setting-refinement, setting-spec | 1 |
| body-arithmetic-or-compare, body-collection-op, body-control, body-disjunction-or-implication, body-parameterized, body-quantifier, field-map, item-const-used, item-free-fn, item-spec, item-type, item-use, multi-file-or-based, setting-assumptions, setting-constants, setting-no-model-entries, setting-refinement, setting-spec, setting-symmetry | 1 |
| body-arithmetic-or-compare, body-collection-op, body-control, body-disjunction-or-implication, body-parameterized, body-quantifier, field-map, item-const-used, item-free-fn, item-spec, item-type, item-use, multi-file-or-based, setting-assumptions, setting-constants, setting-refinement | 1 |
| body-arithmetic-or-compare, body-collection-op, body-control, body-disjunction-or-implication, body-parameterized, body-quantifier, field-map, item-const-used, item-free-fn, item-type, setting-assumptions, setting-constants | 1 |
| body-arithmetic-or-compare, body-collection-op, body-control, body-disjunction-or-implication, body-parameterized, body-quantifier, field-map, item-const-used, item-free-fn, item-type, setting-assumptions, setting-constants, setting-deadlock-checking, setting-invariants-absent | 1 |
| body-arithmetic-or-compare, body-collection-op, body-control, body-disjunction-or-implication, body-parameterized, body-quantifier, field-map, item-const-used, item-type, model-header-not-plain, multi-file-or-based, setting-constants, setting-expect, setting-invariants-absent, setting-step-properties | 1 |
| body-arithmetic-or-compare, body-collection-op, body-control, body-disjunction-or-implication, body-parameterized, body-quantifier, field-map, item-const-used, item-type, setting-constants, setting-invariants-absent, setting-step-properties | 1 |
| body-arithmetic-or-compare, body-collection-op, body-control, body-disjunction-or-implication, body-parameterized, body-quantifier, field-map, item-type, setting-constants | 1 |
| body-arithmetic-or-compare, body-collection-op, body-control, body-disjunction-or-implication, body-parameterized, body-quantifier, field-map, item-type, setting-constants, setting-expect | 1 |
| body-arithmetic-or-compare, body-collection-op, body-control, body-disjunction-or-implication, body-parameterized, body-quantifier, field-set, item-const-used, item-type, model-header-not-plain, multi-file-or-based, setting-constants, setting-deadlock-checking, setting-expect, setting-symmetry | 1 |
| body-arithmetic-or-compare, body-collection-op, body-control, body-disjunction-or-implication, body-parameterized, body-quantifier, field-set, item-const-used, item-type, setting-constants, setting-deadlock-checking, setting-symmetry | 1 |
| body-arithmetic-or-compare, body-collection-op, body-control, body-disjunction-or-implication, body-parameterized, body-quantifier, item-const-used, item-free-fn, item-type, item-type-unused, setting-constants, setting-constraints, setting-deadlock-checking | 1 |
| body-arithmetic-or-compare, body-collection-op, body-control, body-disjunction-or-implication, body-parameterized, body-quantifier, item-const-used, item-spec, item-type, item-type-unused, item-use, multi-file-or-based, setting-constants, setting-refinement | 1 |
| body-arithmetic-or-compare, body-collection-op, body-control, body-disjunction-or-implication, body-parameterized, body-quantifier, item-free-fn, item-spec, item-type, item-type-unused, item-use, multi-file-or-based, setting-deadlock-checking, setting-no-model-entries, setting-refinement, setting-spec | 1 |
| body-arithmetic-or-compare, body-collection-op, body-control, body-disjunction-or-implication, body-parameterized, body-quantifier, item-spec, item-type, item-type-unused, setting-constants, setting-no-model-entries, setting-spec | 1 |
| body-arithmetic-or-compare, body-collection-op, body-control, body-disjunction-or-implication, body-parameterized, body-quantifier, item-spec, item-type, item-type-unused, setting-deadlock-checking, setting-no-model-entries, setting-spec | 1 |
| body-arithmetic-or-compare, body-collection-op, body-control, body-disjunction-or-implication, body-parameterized, body-quantifier, item-type, item-type-unused, setting-constants | 1 |
| body-arithmetic-or-compare, body-collection-op, body-control, body-disjunction-or-implication, body-parameterized, body-quantifier, item-type, model-header-not-plain, multi-file-or-based, setting-deadlock-checking, setting-invariants-absent, setting-temporal-properties, setting-terminal | 1 |
| body-arithmetic-or-compare, body-collection-op, body-control, body-disjunction-or-implication, body-parameterized, body-quantifier, item-type, setting-deadlock-checking, setting-invariants-absent, setting-terminal | 1 |
| body-arithmetic-or-compare, body-collection-op, body-control, body-disjunction-or-implication, body-quantifier, fairness-strict-admission, field-enum-or-named, field-int, field-seq, item-const-used, item-free-fn, item-type, setting-assumptions, setting-constants, setting-deadlock-checking, setting-fairness, setting-temporal-properties | 1 |
| body-arithmetic-or-compare, body-collection-op, body-control, body-disjunction-or-implication, body-quantifier, fairness-strict-admission, field-enum-or-named, field-int, item-const-used, item-free-fn, item-spec, item-type, item-type-unused, item-use, multi-file-or-based, setting-constants, setting-fairness, setting-refinement, setting-temporal-properties | 1 |
| body-arithmetic-or-compare, body-collection-op, body-control, body-disjunction-or-implication, body-quantifier, fairness-strict-admission, field-map, field-seq, field-set, item-const-used, item-free-fn, item-spec, item-type, setting-constants, setting-deadlock-checking, setting-invariants-absent, setting-no-model-entries, setting-spec, setting-temporal-properties | 1 |
| body-arithmetic-or-compare, body-collection-op, body-control, body-disjunction-or-implication, body-quantifier, fairness-strict-admission, field-map, item-const-used, item-free-fn, item-type, setting-assumptions, setting-constants, setting-fairness, setting-temporal-properties | 1 |
| body-arithmetic-or-compare, body-collection-op, body-control, body-disjunction-or-implication, body-quantifier, fairness-strict-admission, item-const-used, item-free-fn, item-spec, item-type, item-type-unused, item-use, multi-file-or-based, setting-constants, setting-deadlock-checking, setting-fairness, setting-refinement, setting-temporal-properties | 1 |
| body-arithmetic-or-compare, body-collection-op, body-control, body-disjunction-or-implication, body-quantifier, fairness-strict-admission, item-const-used, item-free-fn, item-spec, item-type, item-type-unused, item-use, multi-file-or-based, setting-constants, setting-no-model-entries, setting-refinement, setting-spec, setting-temporal-properties | 1 |
| body-arithmetic-or-compare, body-collection-op, body-control, body-disjunction-or-implication, body-quantifier, field-enum-or-named, field-int, field-other, setting-constraints, setting-deadlock-checking | 1 |
| body-arithmetic-or-compare, body-collection-op, body-control, body-disjunction-or-implication, body-quantifier, field-enum-or-named, field-int, field-other, setting-constraints, setting-deadlock-checking, setting-expect | 1 |
| body-arithmetic-or-compare, body-collection-op, body-control, body-disjunction-or-implication, body-quantifier, field-map, field-set, item-const-used, item-free-fn, item-type, setting-assumptions, setting-constants, setting-deadlock-checking | 1 |
| body-arithmetic-or-compare, body-collection-op, body-control, body-parameterized, body-quantifier, fairness-strict-admission, field-enum-or-named, field-int, field-seq, item-const-used, item-free-fn, item-type, setting-assumptions, setting-constants, setting-fairness | 1 |
| body-arithmetic-or-compare, body-collection-op, body-control, body-parameterized, body-quantifier, fairness-strict-admission, field-enum-or-named, field-map, field-option, item-const-used, item-free-fn, item-type, item-type-unused, setting-constants, setting-constraints, setting-deadlock-checking, setting-fairness, setting-temporal-properties | 1 |
| body-arithmetic-or-compare, body-collection-op, body-control, body-parameterized, body-quantifier, fairness-strict-admission, field-enum-or-named, field-map, field-seq, field-set, item-free-fn, item-spec, item-type, item-use, multi-file-or-based, setting-constants, setting-deadlock-checking, setting-fairness, setting-refinement | 1 |
| body-arithmetic-or-compare, body-collection-op, body-control, body-parameterized, body-quantifier, fairness-strict-admission, field-enum-or-named, field-map, item-const-used, item-free-fn, item-type, setting-assumptions, setting-constants, setting-deadlock-checking, setting-fairness, setting-temporal-properties | 1 |
| body-arithmetic-or-compare, body-collection-op, body-control, body-parameterized, body-quantifier, fairness-strict-admission, field-enum-or-named, field-seq, field-set, item-const-used, item-free-fn, item-type, setting-assumptions, setting-constants, setting-deadlock-checking, setting-fairness, setting-temporal-properties | 1 |
| body-arithmetic-or-compare, body-collection-op, body-control, body-parameterized, body-quantifier, fairness-strict-admission, field-enum-or-named, field-seq, item-const-used, item-spec, item-type, item-use, multi-file-or-based, setting-constants, setting-constraints, setting-deadlock-checking, setting-fairness, setting-invariants-absent, setting-refinement, setting-temporal-properties | 1 |
| body-arithmetic-or-compare, body-collection-op, body-control, body-parameterized, body-quantifier, fairness-strict-admission, field-enum-or-named, item-spec, item-type, setting-constants, setting-deadlock-checking, setting-invariants-absent, setting-no-model-entries, setting-spec | 1 |
| body-arithmetic-or-compare, body-collection-op, body-control, body-parameterized, body-quantifier, fairness-strict-admission, field-int, field-map, item-const-used, item-free-fn, item-other, item-type, setting-constants, setting-constraints, setting-fairness, setting-temporal-properties | 1 |
| body-arithmetic-or-compare, body-collection-op, body-control, body-parameterized, body-quantifier, fairness-strict-admission, field-map, field-other, field-set, item-const-used, item-free-fn, item-other, item-type, setting-assumptions, setting-constants, setting-deadlock-checking, setting-fairness, setting-temporal-properties | 1 |
| body-arithmetic-or-compare, body-collection-op, body-control, body-parameterized, body-quantifier, fairness-strict-admission, field-map, field-other, item-const-used, item-free-fn, item-other, item-type, setting-assumptions, setting-constants, setting-deadlock-checking, setting-fairness, setting-temporal-properties | 1 |
| body-arithmetic-or-compare, body-collection-op, body-control, body-parameterized, body-quantifier, fairness-strict-admission, field-map, field-seq, item-free-fn, item-spec, item-type, item-use, multi-file-or-based, setting-constants, setting-deadlock-checking, setting-invariants-absent, setting-no-model-entries, setting-refinement, setting-spec | 1 |
| body-arithmetic-or-compare, body-collection-op, body-control, body-parameterized, body-quantifier, fairness-strict-admission, field-map, field-seq, item-free-fn, item-spec, item-type, item-use, multi-file-or-based, setting-constants, setting-deadlock-checking, setting-no-model-entries, setting-spec, setting-temporal-properties | 1 |
| body-arithmetic-or-compare, body-collection-op, body-control, body-parameterized, body-quantifier, fairness-strict-admission, field-map, field-set, item-const-used, item-free-fn, item-spec, item-type, item-type-unused, item-use, multi-file-or-based, setting-assumptions, setting-constants, setting-deadlock-checking, setting-fairness, setting-refinement | 1 |
| body-arithmetic-or-compare, body-collection-op, body-control, body-parameterized, body-quantifier, fairness-strict-admission, field-map, field-set, item-const-used, item-free-fn, item-type, setting-assumptions, setting-constants, setting-deadlock-checking, setting-fairness, setting-temporal-properties | 1 |
| body-arithmetic-or-compare, body-collection-op, body-control, body-parameterized, body-quantifier, fairness-strict-admission, field-map, field-set, item-const-used, item-other, item-type, setting-assumptions, setting-constants, setting-deadlock-checking, setting-fairness, setting-temporal-properties | 1 |
| body-arithmetic-or-compare, body-collection-op, body-control, body-parameterized, body-quantifier, fairness-strict-admission, field-map, item-const-used, item-free-fn, item-other, item-spec, item-type, setting-assumptions, setting-constants, setting-constraints, setting-deadlock-checking, setting-no-model-entries, setting-spec, setting-temporal-properties | 1 |
| body-arithmetic-or-compare, body-collection-op, body-control, body-parameterized, body-quantifier, fairness-strict-admission, field-map, item-const-used, item-free-fn, item-other, item-spec, item-type, setting-assumptions, setting-constants, setting-deadlock-checking, setting-no-model-entries, setting-spec, setting-temporal-properties | 1 |
| body-arithmetic-or-compare, body-collection-op, body-control, body-parameterized, body-quantifier, fairness-strict-admission, field-map, item-const-used, item-free-fn, item-type, setting-assumptions, setting-constants, setting-fairness, setting-invariants-absent, setting-temporal-properties | 1 |
| body-arithmetic-or-compare, body-collection-op, body-control, body-parameterized, body-quantifier, fairness-strict-admission, field-map, item-spec, item-type, setting-constants, setting-deadlock-checking, setting-no-model-entries, setting-spec, setting-temporal-properties | 1 |
| body-arithmetic-or-compare, body-collection-op, body-control, body-parameterized, body-quantifier, fairness-strict-admission, field-other, setting-deadlock-checking, setting-fairness, setting-invariants-absent, setting-temporal-properties | 1 |
| body-arithmetic-or-compare, body-collection-op, body-control, body-parameterized, body-quantifier, fairness-strict-admission, item-type, item-type-unused, setting-constants, setting-deadlock-checking, setting-fairness | 1 |
| body-arithmetic-or-compare, body-collection-op, body-control, body-parameterized, body-quantifier, fairness-strict-admission, item-type, item-type-unused, setting-constants, setting-deadlock-checking, setting-fairness, setting-temporal-properties | 1 |
| body-arithmetic-or-compare, body-collection-op, body-control, body-parameterized, body-quantifier, field-enum-or-named, field-int, field-other, item-const-used, item-free-fn, item-type, setting-assumptions, setting-constants, setting-deadlock-checking, setting-invariants-absent, setting-temporal-properties | 1 |
| body-arithmetic-or-compare, body-collection-op, body-control, body-parameterized, body-quantifier, field-enum-or-named, field-int, item-const-used, setting-expect | 1 |
| body-arithmetic-or-compare, body-collection-op, body-control, body-parameterized, body-quantifier, field-enum-or-named, field-int, item-const-used, setting-inductive, setting-invariants-absent | 1 |
| body-arithmetic-or-compare, body-collection-op, body-control, body-parameterized, body-quantifier, field-enum-or-named, field-int, item-free-fn, item-type | 1 |
| body-arithmetic-or-compare, body-collection-op, body-control, body-parameterized, body-quantifier, field-enum-or-named, field-int, item-free-fn, item-type, setting-expect | 1 |
| body-arithmetic-or-compare, body-collection-op, body-control, body-parameterized, body-quantifier, field-enum-or-named, field-map, field-set, item-other, item-type, setting-constants, setting-deadlock-checking | 1 |
| body-arithmetic-or-compare, body-collection-op, body-control, body-parameterized, body-quantifier, field-enum-or-named, field-map, item-const-used, item-free-fn, item-type, setting-constants, setting-deadlock-checking | 1 |
| body-arithmetic-or-compare, body-collection-op, body-control, body-parameterized, body-quantifier, field-enum-or-named, field-other, field-seq, item-const-used, item-free-fn, item-type, setting-constants, setting-constraints, setting-deadlock-checking, setting-invariants-absent | 1 |
| body-arithmetic-or-compare, body-collection-op, body-control, body-parameterized, body-quantifier, field-enum-or-named, field-other, item-type, setting-constants, setting-deadlock-checking, setting-invariants-absent | 1 |
| body-arithmetic-or-compare, body-collection-op, body-control, body-parameterized, body-quantifier, field-int, setting-constraints, setting-deadlock-checking | 1 |
| body-arithmetic-or-compare, body-collection-op, body-control, body-parameterized, body-quantifier, field-int, setting-constraints, setting-deadlock-checking, setting-expect | 1 |
| body-arithmetic-or-compare, body-collection-op, body-control, body-parameterized, body-quantifier, field-map, field-set, item-const-used, item-free-fn, item-other, item-type, setting-assumptions, setting-constants, setting-deadlock-checking | 1 |
| body-arithmetic-or-compare, body-collection-op, body-control, body-parameterized, body-quantifier, field-map, field-set, item-const-used, item-free-fn, item-type, setting-assumptions, setting-constants, setting-deadlock-checking, setting-invariants-absent | 1 |
| body-arithmetic-or-compare, body-collection-op, body-control, body-parameterized, body-quantifier, field-map, field-set, item-const-used, item-other, item-type, setting-assumptions, setting-constants, setting-deadlock-checking, setting-temporal-properties | 1 |
| body-arithmetic-or-compare, body-collection-op, body-control, body-parameterized, body-quantifier, field-map, item-const-used, item-free-fn, item-type, setting-assumptions, setting-constants, setting-deadlock-checking | 1 |
| body-arithmetic-or-compare, body-collection-op, body-control, body-parameterized, body-quantifier, field-other, setting-deadlock-checking, setting-invariants-absent | 1 |
| body-arithmetic-or-compare, body-collection-op, body-control, body-parameterized, body-quantifier, field-other, setting-deadlock-checking, setting-invariants-absent, setting-step-properties | 1 |
| body-arithmetic-or-compare, body-collection-op, body-control, body-parameterized, body-quantifier, item-const-used, item-free-fn, item-spec, item-type, setting-constants, setting-deadlock-checking, setting-invariants-absent, setting-no-model-entries, setting-spec | 1 |
| body-arithmetic-or-compare, body-collection-op, body-control, body-parameterized, body-quantifier, item-const-used, item-free-fn, item-spec, item-type-unused, setting-constants, setting-deadlock-checking, setting-no-model-entries, setting-spec, setting-step-properties | 1 |
| body-arithmetic-or-compare, body-collection-op, body-control, body-parameterized, body-quantifier, item-const-used, item-spec, item-type, item-type-unused, setting-constants, setting-deadlock-checking, setting-invariants-absent, setting-no-model-entries, setting-spec, setting-step-properties | 1 |
| body-arithmetic-or-compare, body-collection-op, body-control, body-parameterized, body-quantifier, item-free-fn, item-spec, item-type, item-type-unused, item-use, multi-file-or-based, setting-invariants-absent, setting-no-model-entries, setting-refinement, setting-spec | 1 |
| body-arithmetic-or-compare, body-collection-op, body-control, body-parameterized, body-quantifier, item-free-fn, item-type, setting-constants, setting-deadlock-checking, setting-invariants-absent | 1 |
| body-arithmetic-or-compare, body-collection-op, body-control, body-quantifier, fairness-strict-admission, field-enum-or-named, field-set, item-const-used, item-free-fn, item-type, setting-assumptions, setting-constants, setting-deadlock-checking, setting-fairness, setting-temporal-properties | 1 |
| body-arithmetic-or-compare, body-collection-op, body-control, body-quantifier, fairness-strict-admission, field-set, item-free-fn, item-spec, item-type, setting-assumptions, setting-constants, setting-fairness, setting-temporal-properties | 1 |
| body-arithmetic-or-compare, body-collection-op, body-control, body-quantifier, fairness-strict-admission, item-const-used, item-free-fn, item-spec, item-type, item-type-unused, setting-constants, setting-deadlock-checking, setting-no-model-entries, setting-spec, setting-temporal-properties | 1 |
| body-arithmetic-or-compare, body-collection-op, body-control, body-quantifier, field-enum-or-named, field-int, field-seq, item-const-used, item-free-fn, item-type, setting-assumptions, setting-constants, setting-constraints, setting-deadlock-checking | 1 |
| body-arithmetic-or-compare, body-collection-op, body-control, body-quantifier, field-enum-or-named, field-other, item-type, setting-constants, setting-deadlock-checking, setting-invariants-absent | 1 |
| body-arithmetic-or-compare, body-collection-op, body-control, body-quantifier, field-enum-or-named, item-const-used, item-type, setting-constants, setting-invariants-absent, setting-temporal-properties | 1 |
| body-arithmetic-or-compare, body-collection-op, body-control, body-quantifier, field-int, field-seq, item-free-fn | 1 |
| body-arithmetic-or-compare, body-collection-op, body-control, body-quantifier, field-int, field-seq, item-free-fn, setting-expect | 1 |
| body-arithmetic-or-compare, body-collection-op, body-control, body-quantifier, field-int, setting-deadlock-checking | 1 |
| body-arithmetic-or-compare, body-collection-op, body-control, body-quantifier, field-set, item-const-used, item-free-fn, item-type, setting-assumptions, setting-constants | 1 |
| body-arithmetic-or-compare, body-collection-op, body-control, body-quantifier, field-set, item-const-used, item-other, setting-deadlock-checking | 1 |
| body-arithmetic-or-compare, body-collection-op, body-control, body-quantifier, field-set, item-free-fn, item-spec, item-type, setting-assumptions, setting-constants | 1 |
| body-arithmetic-or-compare, body-collection-op, body-control, body-quantifier, field-set, item-free-fn, item-spec, item-type, setting-assumptions, setting-constants, setting-no-model-entries, setting-spec | 1 |
| body-arithmetic-or-compare, body-collection-op, body-control, body-quantifier, field-set, item-type, setting-constants, setting-deadlock-checking | 1 |
| body-arithmetic-or-compare, body-collection-op, body-control, body-quantifier, field-set, item-type, setting-constants, setting-deadlock-checking, setting-expect | 1 |
| body-arithmetic-or-compare, body-collection-op, body-control, body-quantifier, item-spec, item-type, item-type-unused, setting-invariants-absent, setting-no-model-entries, setting-spec | 1 |
| body-arithmetic-or-compare, body-collection-op, body-quantifier, field-int, field-map, item-const-used, item-free-fn, item-type, setting-assumptions, setting-constants, setting-deadlock-checking | 1 |
| body-arithmetic-or-compare, body-control, body-disjunction-or-implication, body-parameterized, body-quantifier, fairness-strict-admission, field-int, model-header-not-plain, multi-file-or-based, setting-expect, setting-fairness, setting-invariants-absent, setting-temporal-properties | 1 |
| body-arithmetic-or-compare, body-control, body-disjunction-or-implication, body-parameterized, body-quantifier, fairness-strict-admission, field-int, model-header-not-plain, multi-file-or-based, setting-fairness, setting-invariants-absent, setting-temporal-properties | 1 |
| body-arithmetic-or-compare, body-control, body-disjunction-or-implication, body-parameterized, body-quantifier, field-enum-or-named, field-int, item-const-used, item-type, model-header-not-plain, multi-file-or-based, setting-constants, setting-step-properties | 1 |
| body-arithmetic-or-compare, body-control, body-disjunction-or-implication, body-parameterized, body-quantifier, field-enum-or-named, field-int, item-const-used, item-type, setting-constants, setting-step-properties | 1 |
| body-arithmetic-or-compare, body-control, body-disjunction-or-implication, body-parameterized, body-quantifier, field-int, model-header-not-plain, multi-file-or-based, setting-invariants-absent, setting-temporal-properties | 1 |
| body-arithmetic-or-compare, body-control, body-disjunction-or-implication, body-parameterized, body-quantifier, field-int, setting-invariants-absent | 1 |
| body-arithmetic-or-compare, body-control, body-disjunction-or-implication, body-parameterized, body-quantifier, item-type, item-type-unused, model-header-not-plain, multi-file-or-based, setting-deadlock-checking, setting-invariants-absent, setting-step-properties, setting-temporal-properties, setting-terminal | 1 |
| body-arithmetic-or-compare, body-control, body-disjunction-or-implication, body-parameterized, body-quantifier, item-type, item-type-unused, setting-deadlock-checking, setting-invariants-absent, setting-step-properties, setting-terminal | 1 |
| body-arithmetic-or-compare, body-control, body-disjunction-or-implication, body-quantifier, field-enum-or-named, item-type, model-header-not-plain, multi-file-or-based, setting-constants, setting-deadlock-checking, setting-expect, setting-invariants-absent, setting-temporal-properties | 1 |
| body-arithmetic-or-compare, body-control, body-disjunction-or-implication, body-quantifier, field-enum-or-named, item-type, setting-constants, setting-deadlock-checking, setting-invariants-absent, setting-temporal-properties | 1 |
| body-arithmetic-or-compare, body-control, body-disjunction-or-implication, body-quantifier, item-type-unused, model-header-not-plain, multi-file-or-based, setting-deadlock-checking, setting-invariants-absent, setting-temporal-properties | 1 |
| body-arithmetic-or-compare, body-control, body-disjunction-or-implication, field-enum-or-named, field-int, field-other | 1 |
| body-arithmetic-or-compare, body-control, body-parameterized, field-other, item-const-used, model-header-not-plain, multi-file-or-based, setting-constants, setting-deadlock-checking, setting-expect, setting-invariants-absent, setting-step-properties, setting-terminal | 1 |
| body-arithmetic-or-compare, body-control, body-parameterized, field-other, item-const-used, setting-constants, setting-deadlock-checking, setting-invariants-absent, setting-step-properties, setting-terminal | 1 |
| body-arithmetic-or-compare, body-control, body-quantifier, fairness-strict-admission, item-type-unused, model-header-not-plain, multi-file-or-based, setting-deadlock-checking, setting-expect, setting-fairness, setting-invariants-absent, setting-temporal-properties, setting-terminal | 1 |
| body-arithmetic-or-compare, body-control, body-quantifier, fairness-strict-admission, item-type-unused, setting-deadlock-checking, setting-fairness, setting-invariants-absent, setting-temporal-properties, setting-terminal | 1 |
| body-arithmetic-or-compare, body-control, body-quantifier, field-enum-or-named, field-int, item-const-used | 1 |
| body-arithmetic-or-compare, body-control, body-quantifier, field-enum-or-named, field-int, item-const-used, setting-expect | 1 |
| body-arithmetic-or-compare, body-control, body-quantifier, field-int, item-const-used, item-free-fn, model-header-not-plain, multi-file-or-based, setting-assumptions, setting-constants, setting-expect, setting-inductive | 1 |
| body-arithmetic-or-compare, body-control, body-quantifier, field-int, item-const-used, item-free-fn, setting-assumptions, setting-constants, setting-inductive | 1 |
| body-arithmetic-or-compare, body-control, body-quantifier, field-int, item-const-used, model-header-not-plain, multi-file-or-based, setting-constants, setting-expect, setting-inductive | 1 |
| body-arithmetic-or-compare, body-control, body-quantifier, field-int, item-const-used, setting-constants, setting-inductive | 1 |
| body-arithmetic-or-compare, body-control, body-quantifier, field-other, item-const-used, model-header-not-plain, multi-file-or-based, setting-constants, setting-deadlock-checking, setting-expect, setting-hidden, setting-invariants-absent, setting-temporal-properties, setting-terminal | 1 |
| body-arithmetic-or-compare, body-control, body-quantifier, field-other, item-const-used, setting-constants, setting-deadlock-checking, setting-hidden, setting-invariants-absent, setting-terminal | 1 |
| body-arithmetic-or-compare, body-control, body-quantifier, field-other, item-free-fn, setting-deadlock-checking | 1 |
| body-arithmetic-or-compare, body-control, field-other | 1 |
| body-arithmetic-or-compare, body-control, field-other, model-header-not-plain, multi-file-or-based, setting-expect | 1 |
| body-collection-op, body-control, body-quantifier, item-const-used, model-header-not-plain, multi-file-or-based, setting-constants, setting-deadlock-checking, setting-expect, setting-invariants-absent, setting-temporal-properties | 1 |
| body-collection-op, body-control, body-quantifier, item-const-used, setting-constants, setting-deadlock-checking, setting-invariants-absent, setting-temporal-properties | 1 |
| item-const-used, item-free-fn, item-type, item-type-unused, setting-assumptions, setting-constants, setting-deadlock-checking, setting-invariants-absent, setting-no-model-entries | 1 |
| item-free-fn, item-type, setting-assumptions, setting-constants, setting-deadlock-checking, setting-invariants-absent, setting-no-model-entries | 1 |
| item-free-fn, item-type, setting-assumptions, setting-deadlock-checking, setting-invariants-absent, setting-no-model-entries | 1 |

## pinned (264)

### Exact eligibility

| Measure | Match | No match | Unknown |
| --- | ---: | ---: | ---: |
| b0 | 0 | 264 | 0 |

### Estimated opportunities

| Extension set | Estimated total | Additional over B0 |
| --- | ---: | ---: |
| b0-minus-harmless | 0 | 0 |
| b0-plus-deadlock | 0 | 0 |
| b0-plus-enum-fields | 0 | 0 |
| b0-plus-fairness | 0 | 0 |
| b0-plus-int-fields | 0 | 0 |
| b0-plus-quantification | 0 | 0 |
| b1-language-surface | 13 | 13 |

### Overlapping blockers

| Blocker | Count |
| --- | ---: |
| body-control | 256 |
| body-arithmetic-or-compare | 255 |
| body-quantifier | 253 |
| item-type | 229 |
| setting-constants | 229 |
| body-collection-op | 207 |
| body-parameterized | 206 |
| body-disjunction-or-implication | 172 |
| item-const-used | 169 |
| setting-deadlock-checking | 169 |
| field-map | 134 |
| item-free-fn | 132 |
| setting-temporal-properties | 106 |
| field-enum-or-named | 101 |
| setting-assumptions | 96 |
| multi-file-or-based | 89 |
| setting-invariants-absent | 89 |
| item-spec | 80 |
| setting-fairness | 67 |
| item-type-unused | 60 |
| field-int | 57 |
| field-set | 57 |
| setting-no-model-entries | 55 |
| model-header-not-plain | 50 |
| setting-spec | 48 |
| item-other | 45 |
| item-use | 43 |
| field-seq | 41 |
| setting-step-properties | 38 |
| setting-expect | 36 |
| field-other | 35 |
| field-option | 33 |
| setting-constraints | 33 |
| setting-refinement | 33 |
| setting-terminal | 19 |
| setting-symmetry | 16 |
| setting-inductive | 10 |
| setting-invariants-shape | 9 |
| item-trait | 8 |
| setting-rankings | 4 |
| setting-hidden | 2 |
| setting-log | 1 |
| setting-step-constraints | 1 |
| fairness-strict-admission | Unavailable for this snapshot |
| item-const-unused | 0 |
| item-enum | 0 |
| other-body-form | 0 |
| record-derive | 0 |
| setting-extra-settings | 0 |
| unparsed-file | 0 |

| Exact blocker set | Count |
| --- | ---: |
| body-arithmetic-or-compare, body-collection-op, body-control, body-disjunction-or-implication, body-parameterized, body-quantifier, field-map, field-seq, item-spec, item-type, setting-constants, setting-constraints, setting-deadlock-checking, setting-no-model-entries, setting-spec, setting-temporal-properties | 8 |
| body-arithmetic-or-compare, body-collection-op, body-control, body-disjunction-or-implication, body-parameterized, body-quantifier, field-enum-or-named, field-map, field-option, item-spec, item-type, setting-constants, setting-invariants-absent, setting-no-model-entries, setting-spec, setting-temporal-properties | 5 |
| body-arithmetic-or-compare, body-collection-op, body-control, body-disjunction-or-implication, body-parameterized, body-quantifier, field-int, field-map, field-seq, field-set, item-const-used, item-free-fn, item-other, item-type, item-type-unused, setting-assumptions, setting-constants, setting-deadlock-checking | 4 |
| body-arithmetic-or-compare, body-collection-op, body-control, body-parameterized, body-quantifier, item-const-used, item-other, item-type, item-type-unused, setting-constants, setting-deadlock-checking, setting-fairness, setting-temporal-properties | 4 |
| body-arithmetic-or-compare, body-control, body-disjunction-or-implication, body-parameterized, body-quantifier, field-enum-or-named, field-int, item-const-used, item-type, model-header-not-plain, multi-file-or-based, setting-constants, setting-expect, setting-step-properties | 4 |
| body-arithmetic-or-compare, body-collection-op, body-control, body-disjunction-or-implication, body-parameterized, body-quantifier, field-enum-or-named, field-map, field-option, item-spec, item-type, setting-constants, setting-no-model-entries, setting-spec | 3 |
| body-arithmetic-or-compare, body-collection-op, body-control, body-disjunction-or-implication, body-parameterized, body-quantifier, field-enum-or-named, field-map, field-set, item-const-used, item-free-fn, item-other, item-type, item-type-unused, setting-assumptions, setting-constants, setting-deadlock-checking, setting-fairness | 3 |
| body-arithmetic-or-compare, body-collection-op, body-control, body-disjunction-or-implication, body-parameterized, body-quantifier, field-enum-or-named, field-map, item-const-used, item-free-fn, item-other, item-spec, item-type, item-use, multi-file-or-based, setting-assumptions, setting-constants, setting-constraints, setting-inductive, setting-no-model-entries, setting-rankings, setting-refinement, setting-spec, setting-temporal-properties | 3 |
| body-arithmetic-or-compare, body-collection-op, body-control, body-disjunction-or-implication, body-parameterized, body-quantifier, item-const-used, item-spec, item-type, item-type-unused, item-use, multi-file-or-based, setting-constants | 3 |
| body-arithmetic-or-compare, body-collection-op, body-control, body-parameterized, body-quantifier, field-other, item-const-used, item-free-fn, setting-assumptions, setting-constants, setting-deadlock-checking, setting-fairness, setting-invariants-absent, setting-step-properties, setting-temporal-properties | 3 |
| body-arithmetic-or-compare, body-control, body-disjunction-or-implication, body-parameterized, body-quantifier, field-enum-or-named, field-int, item-const-used, item-type, model-header-not-plain, multi-file-or-based, setting-constants, setting-expect, setting-invariants-shape, setting-step-properties, setting-temporal-properties | 3 |
| body-arithmetic-or-compare, body-control, body-disjunction-or-implication, body-quantifier, field-enum-or-named, item-type, model-header-not-plain, multi-file-or-based, setting-constants, setting-expect, setting-invariants-absent, setting-temporal-properties | 3 |
| body-arithmetic-or-compare, body-collection-op, body-control, body-disjunction-or-implication, body-parameterized, body-quantifier, field-enum-or-named, field-int, field-map, field-option, field-set, item-const-used, item-free-fn, item-type, setting-assumptions, setting-constants, setting-deadlock-checking, setting-fairness, setting-step-properties, setting-symmetry | 2 |
| body-arithmetic-or-compare, body-collection-op, body-control, body-disjunction-or-implication, body-parameterized, body-quantifier, field-enum-or-named, field-int, field-map, field-option, item-const-used, item-free-fn, item-type, item-type-unused, setting-constants, setting-constraints, setting-deadlock-checking, setting-symmetry | 2 |
| body-arithmetic-or-compare, body-collection-op, body-control, body-disjunction-or-implication, body-parameterized, body-quantifier, field-enum-or-named, field-int, field-map, item-const-used, item-free-fn, item-type, setting-assumptions, setting-constants, setting-constraints, setting-fairness, setting-temporal-properties | 2 |
| body-arithmetic-or-compare, body-collection-op, body-control, body-disjunction-or-implication, body-parameterized, body-quantifier, field-enum-or-named, field-int, field-map, item-const-used, item-free-fn, item-type, setting-constants, setting-fairness, setting-temporal-properties | 2 |
| body-arithmetic-or-compare, body-collection-op, body-control, body-disjunction-or-implication, body-parameterized, body-quantifier, field-enum-or-named, field-int, field-seq, item-const-used, item-free-fn, item-type, model-header-not-plain, multi-file-or-based, setting-constants, setting-deadlock-checking, setting-expect, setting-invariants-absent, setting-step-properties, setting-terminal | 2 |
| body-arithmetic-or-compare, body-collection-op, body-control, body-disjunction-or-implication, body-parameterized, body-quantifier, field-enum-or-named, field-int, field-seq, item-const-used, item-free-fn, item-type, model-header-not-plain, multi-file-or-based, setting-constants, setting-deadlock-checking, setting-expect, setting-terminal | 2 |
| body-arithmetic-or-compare, body-collection-op, body-control, body-disjunction-or-implication, body-parameterized, body-quantifier, field-enum-or-named, field-map, field-option, field-set, item-const-used, item-free-fn, item-spec, item-type, item-use, multi-file-or-based, setting-assumptions, setting-constants, setting-deadlock-checking, setting-refinement | 2 |
| body-arithmetic-or-compare, body-collection-op, body-control, body-disjunction-or-implication, body-parameterized, body-quantifier, field-enum-or-named, field-map, field-option, field-set, item-const-used, item-free-fn, item-type, setting-assumptions, setting-constants, setting-deadlock-checking | 2 |
| body-arithmetic-or-compare, body-collection-op, body-control, body-disjunction-or-implication, body-parameterized, body-quantifier, field-enum-or-named, field-map, field-set, item-const-used, item-free-fn, item-other, item-type, item-type-unused, setting-assumptions, setting-constants, setting-deadlock-checking, setting-fairness, setting-temporal-properties | 2 |
| body-arithmetic-or-compare, body-collection-op, body-control, body-disjunction-or-implication, body-parameterized, body-quantifier, field-map, field-other, field-seq, field-set, item-const-used, item-spec, item-trait, item-type, item-use, model-header-not-plain, multi-file-or-based, setting-constants, setting-deadlock-checking | 2 |
| body-arithmetic-or-compare, body-collection-op, body-control, body-disjunction-or-implication, body-parameterized, body-quantifier, field-map, item-const-used, item-free-fn, item-type, setting-assumptions, setting-constants, setting-deadlock-checking | 2 |
| body-arithmetic-or-compare, body-collection-op, body-control, body-disjunction-or-implication, body-parameterized, body-quantifier, field-map, item-const-used, item-type, setting-constants, setting-deadlock-checking | 2 |
| body-arithmetic-or-compare, body-collection-op, body-control, body-disjunction-or-implication, body-parameterized, body-quantifier, item-free-fn, item-spec, item-type, item-type-unused, item-use, multi-file-or-based, setting-invariants-absent, setting-refinement | 2 |
| body-arithmetic-or-compare, body-collection-op, body-control, body-disjunction-or-implication, body-parameterized, body-quantifier, item-type, model-header-not-plain, multi-file-or-based, setting-deadlock-checking, setting-expect, setting-terminal | 2 |
| body-arithmetic-or-compare, body-collection-op, body-control, body-disjunction-or-implication, body-quantifier, item-const-used, item-free-fn, item-type, item-type-unused, setting-constants, setting-deadlock-checking | 2 |
| body-arithmetic-or-compare, body-collection-op, body-control, body-parameterized, body-quantifier, field-enum-or-named, field-map, field-option, field-other, field-seq, field-set, item-const-used, item-free-fn, item-other, item-type, setting-assumptions, setting-constants, setting-deadlock-checking, setting-symmetry | 2 |
| body-arithmetic-or-compare, body-collection-op, body-control, body-parameterized, body-quantifier, field-int, field-map, field-seq, item-trait, item-type, setting-constants, setting-deadlock-checking, setting-invariants-absent | 2 |
| body-arithmetic-or-compare, body-collection-op, body-control, body-parameterized, body-quantifier, field-map, field-other, item-trait, item-type, setting-constants, setting-invariants-absent | 2 |
| body-arithmetic-or-compare, body-collection-op, body-control, body-parameterized, body-quantifier, item-type, item-type-unused, setting-constants | 2 |
| body-arithmetic-or-compare, body-collection-op, body-control, body-quantifier, field-enum-or-named, item-const-used, item-type, model-header-not-plain, multi-file-or-based, setting-constants, setting-expect, setting-invariants-absent, setting-temporal-properties | 2 |
| body-arithmetic-or-compare, body-control, body-disjunction-or-implication, body-parameterized, body-quantifier, field-enum-or-named, field-int, item-const-used, item-type, model-header-not-plain, multi-file-or-based, setting-constants, setting-expect, setting-invariants-shape, setting-step-properties | 2 |
| body-arithmetic-or-compare, body-control, body-disjunction-or-implication, body-parameterized, body-quantifier, field-enum-or-named, field-int, item-const-used, item-type, model-header-not-plain, multi-file-or-based, setting-constants, setting-invariants-shape, setting-step-properties | 2 |
| body-arithmetic-or-compare, body-control, body-disjunction-or-implication, body-parameterized, body-quantifier, field-enum-or-named, field-int, item-const-used, item-type, model-header-not-plain, multi-file-or-based, setting-constants, setting-invariants-shape, setting-step-properties, setting-temporal-properties | 2 |
| body-arithmetic-or-compare, body-control, body-disjunction-or-implication, body-parameterized, body-quantifier, item-type, item-type-unused, model-header-not-plain, multi-file-or-based, setting-deadlock-checking, setting-expect, setting-step-properties, setting-terminal | 2 |
| body-arithmetic-or-compare, body-control, body-disjunction-or-implication, body-quantifier, field-enum-or-named, item-type, setting-constants, setting-invariants-absent, setting-temporal-properties | 2 |
| body-arithmetic-or-compare, body-control, body-disjunction-or-implication, body-quantifier, item-type-unused, model-header-not-plain, multi-file-or-based, setting-deadlock-checking, setting-expect, setting-invariants-absent, setting-temporal-properties | 2 |
| body-arithmetic-or-compare, body-control, body-disjunction-or-implication, body-quantifier, item-type-unused, setting-deadlock-checking, setting-invariants-absent, setting-temporal-properties | 2 |
| body-arithmetic-or-compare, body-control, body-quantifier, field-enum-or-named, item-const-used, item-type, setting-assumptions, setting-constants, setting-deadlock-checking, setting-fairness, setting-invariants-absent, setting-temporal-properties | 2 |
| item-const-used, item-free-fn, item-type, setting-assumptions, setting-constants, setting-deadlock-checking, setting-invariants-absent, setting-no-model-entries | 2 |
| item-const-used, item-free-fn, setting-assumptions, setting-constants, setting-deadlock-checking, setting-invariants-absent, setting-no-model-entries | 2 |
| body-arithmetic-or-compare, body-collection-op, body-control, body-disjunction-or-implication, body-parameterized, body-quantifier, field-enum-or-named, field-int, field-map, item-const-used, item-free-fn, item-type, setting-assumptions, setting-constants, setting-constraints, setting-fairness | 1 |
| body-arithmetic-or-compare, body-collection-op, body-control, body-disjunction-or-implication, body-parameterized, body-quantifier, field-enum-or-named, field-int, field-map, item-const-used, item-free-fn, item-type, setting-constants, setting-deadlock-checking, setting-fairness, setting-step-properties, setting-temporal-properties | 1 |
| body-arithmetic-or-compare, body-collection-op, body-control, body-disjunction-or-implication, body-parameterized, body-quantifier, field-enum-or-named, field-int, field-seq, item-const-used, item-free-fn, item-type, setting-constants, setting-deadlock-checking, setting-invariants-absent, setting-terminal | 1 |
| body-arithmetic-or-compare, body-collection-op, body-control, body-disjunction-or-implication, body-parameterized, body-quantifier, field-enum-or-named, field-map, field-option, field-other, field-set, item-const-used, item-free-fn, item-type, setting-assumptions, setting-constants, setting-deadlock-checking | 1 |
| body-arithmetic-or-compare, body-collection-op, body-control, body-disjunction-or-implication, body-parameterized, body-quantifier, field-enum-or-named, field-map, field-option, field-seq, item-const-used, item-free-fn, item-type, setting-assumptions, setting-constants, setting-deadlock-checking | 1 |
| body-arithmetic-or-compare, body-collection-op, body-control, body-disjunction-or-implication, body-parameterized, body-quantifier, field-enum-or-named, field-map, field-option, field-set, item-const-used, item-free-fn, item-spec, item-type, item-use, multi-file-or-based, setting-assumptions, setting-constants, setting-deadlock-checking, setting-refinement, setting-symmetry | 1 |
| body-arithmetic-or-compare, body-collection-op, body-control, body-disjunction-or-implication, body-parameterized, body-quantifier, field-enum-or-named, field-map, field-option, field-set, item-const-used, item-type, setting-assumptions, setting-constants, setting-deadlock-checking | 1 |
| body-arithmetic-or-compare, body-collection-op, body-control, body-disjunction-or-implication, body-parameterized, body-quantifier, field-enum-or-named, field-map, field-option, field-set, item-free-fn, item-type, item-type-unused, setting-constants, setting-deadlock-checking, setting-fairness, setting-invariants-absent, setting-temporal-properties | 1 |
| body-arithmetic-or-compare, body-collection-op, body-control, body-disjunction-or-implication, body-parameterized, body-quantifier, field-enum-or-named, field-map, field-option, field-set, item-free-fn, item-type, item-type-unused, setting-constants, setting-deadlock-checking, setting-symmetry | 1 |
| body-arithmetic-or-compare, body-collection-op, body-control, body-disjunction-or-implication, body-parameterized, body-quantifier, field-enum-or-named, field-map, field-option, field-set, item-spec, item-type, item-use, multi-file-or-based, setting-constants, setting-deadlock-checking, setting-refinement, setting-symmetry | 1 |
| body-arithmetic-or-compare, body-collection-op, body-control, body-disjunction-or-implication, body-parameterized, body-quantifier, field-enum-or-named, field-map, field-option, item-spec, item-type, setting-constants, setting-invariants-absent, setting-no-model-entries, setting-spec | 1 |
| body-arithmetic-or-compare, body-collection-op, body-control, body-disjunction-or-implication, body-parameterized, body-quantifier, field-enum-or-named, field-map, field-option, item-spec, item-type, setting-constants, setting-no-model-entries, setting-spec, setting-step-properties, setting-temporal-properties | 1 |
| body-arithmetic-or-compare, body-collection-op, body-control, body-disjunction-or-implication, body-parameterized, body-quantifier, field-enum-or-named, field-map, field-option, item-spec, item-type, setting-constants, setting-no-model-entries, setting-spec, setting-temporal-properties | 1 |
| body-arithmetic-or-compare, body-collection-op, body-control, body-disjunction-or-implication, body-parameterized, body-quantifier, field-enum-or-named, field-map, field-option, item-type, setting-constants, setting-fairness | 1 |
| body-arithmetic-or-compare, body-collection-op, body-control, body-disjunction-or-implication, body-parameterized, body-quantifier, field-enum-or-named, field-map, field-other, item-free-fn, item-spec, item-type, item-type-unused, item-use, multi-file-or-based, setting-deadlock-checking, setting-inductive, setting-refinement | 1 |
| body-arithmetic-or-compare, body-collection-op, body-control, body-disjunction-or-implication, body-parameterized, body-quantifier, field-enum-or-named, field-map, item-const-used, item-free-fn, item-other, item-spec, item-type, item-use, model-header-not-plain, multi-file-or-based, setting-assumptions, setting-constants, setting-constraints, setting-inductive, setting-no-model-entries, setting-rankings, setting-refinement, setting-spec, setting-temporal-properties | 1 |
| body-arithmetic-or-compare, body-collection-op, body-control, body-disjunction-or-implication, body-parameterized, body-quantifier, field-enum-or-named, field-map, item-const-used, item-free-fn, item-other, item-spec, item-type, item-use, multi-file-or-based, setting-assumptions, setting-constants | 1 |
| body-arithmetic-or-compare, body-collection-op, body-control, body-disjunction-or-implication, body-parameterized, body-quantifier, field-enum-or-named, field-map, item-const-used, item-free-fn, item-other, item-spec, item-type, item-use, multi-file-or-based, setting-assumptions, setting-constants, setting-constraints, setting-inductive, setting-no-model-entries, setting-spec | 1 |
| body-arithmetic-or-compare, body-collection-op, body-control, body-disjunction-or-implication, body-parameterized, body-quantifier, field-enum-or-named, field-map, item-const-used, item-free-fn, item-other, item-spec, item-type, item-use, multi-file-or-based, setting-assumptions, setting-constants, setting-fairness, setting-refinement, setting-temporal-properties | 1 |
| body-arithmetic-or-compare, body-collection-op, body-control, body-disjunction-or-implication, body-parameterized, body-quantifier, field-enum-or-named, field-map, item-const-used, item-free-fn, item-other, item-type, item-type-unused, setting-constants, setting-constraints, setting-deadlock-checking, setting-fairness, setting-temporal-properties | 1 |
| body-arithmetic-or-compare, body-collection-op, body-control, body-disjunction-or-implication, body-parameterized, body-quantifier, field-enum-or-named, field-map, item-const-used, item-free-fn, item-other, item-type, setting-assumptions, setting-constants, setting-deadlock-checking | 1 |
| body-arithmetic-or-compare, body-collection-op, body-control, body-disjunction-or-implication, body-parameterized, body-quantifier, field-enum-or-named, field-map, item-const-used, item-type, setting-constants, setting-deadlock-checking, setting-fairness | 1 |
| body-arithmetic-or-compare, body-collection-op, body-control, body-disjunction-or-implication, body-parameterized, body-quantifier, field-enum-or-named, field-seq, item-const-used, item-free-fn, item-spec, item-type, item-use, multi-file-or-based, setting-assumptions, setting-constants, setting-deadlock-checking, setting-refinement, setting-step-properties, setting-symmetry | 1 |
| body-arithmetic-or-compare, body-collection-op, body-control, body-disjunction-or-implication, body-parameterized, body-quantifier, field-int, field-map, field-option, item-const-used, item-free-fn, item-type, setting-assumptions, setting-constants | 1 |
| body-arithmetic-or-compare, body-collection-op, body-control, body-disjunction-or-implication, body-parameterized, body-quantifier, field-int, field-map, field-other, item-const-used, item-spec, item-type, item-type-unused, item-use, multi-file-or-based, setting-assumptions, setting-constants, setting-deadlock-checking, setting-refinement | 1 |
| body-arithmetic-or-compare, body-collection-op, body-control, body-disjunction-or-implication, body-parameterized, body-quantifier, field-int, field-map, item-const-used, item-free-fn, item-type, setting-assumptions, setting-constants, setting-deadlock-checking, setting-fairness, setting-temporal-properties | 1 |
| body-arithmetic-or-compare, body-collection-op, body-control, body-disjunction-or-implication, body-parameterized, body-quantifier, field-int, field-map, item-const-used, item-type, model-header-not-plain, multi-file-or-based, setting-constants, setting-expect, setting-invariants-absent, setting-step-properties | 1 |
| body-arithmetic-or-compare, body-collection-op, body-control, body-disjunction-or-implication, body-parameterized, body-quantifier, field-int, field-map, item-const-used, item-type, setting-constants, setting-invariants-absent, setting-step-properties | 1 |
| body-arithmetic-or-compare, body-collection-op, body-control, body-disjunction-or-implication, body-parameterized, body-quantifier, field-map, field-option, field-set, item-spec, item-type, item-use, multi-file-or-based, setting-constants, setting-deadlock-checking, setting-no-model-entries, setting-refinement, setting-spec, setting-symmetry | 1 |
| body-arithmetic-or-compare, body-collection-op, body-control, body-disjunction-or-implication, body-parameterized, body-quantifier, field-map, field-option, field-set, item-spec, item-type, setting-constants, setting-deadlock-checking, setting-no-model-entries, setting-spec, setting-symmetry | 1 |
| body-arithmetic-or-compare, body-collection-op, body-control, body-disjunction-or-implication, body-parameterized, body-quantifier, field-map, field-other, field-seq, field-set, item-const-used, item-spec, item-trait, item-type, item-use, model-header-not-plain, multi-file-or-based, setting-constants, setting-deadlock-checking, setting-fairness, setting-refinement | 1 |
| body-arithmetic-or-compare, body-collection-op, body-control, body-disjunction-or-implication, body-parameterized, body-quantifier, field-map, field-other, field-seq, field-set, item-const-used, item-spec, item-trait, item-type, item-use, multi-file-or-based, setting-constants, setting-deadlock-checking | 1 |
| body-arithmetic-or-compare, body-collection-op, body-control, body-disjunction-or-implication, body-parameterized, body-quantifier, field-map, field-other, field-seq, item-const-used, item-free-fn, item-other, item-spec, item-type, item-use, multi-file-or-based, setting-assumptions, setting-constants, setting-deadlock-checking, setting-fairness, setting-invariants-absent, setting-refinement | 1 |
| body-arithmetic-or-compare, body-collection-op, body-control, body-disjunction-or-implication, body-parameterized, body-quantifier, field-map, field-other, field-seq, item-const-used, item-free-fn, item-other, item-spec, item-type, item-use, multi-file-or-based, setting-assumptions, setting-constants, setting-deadlock-checking, setting-refinement | 1 |
| body-arithmetic-or-compare, body-collection-op, body-control, body-disjunction-or-implication, body-parameterized, body-quantifier, field-map, field-other, item-const-used, item-free-fn, item-type, setting-assumptions, setting-constants, setting-deadlock-checking, setting-fairness, setting-invariants-absent, setting-temporal-properties | 1 |
| body-arithmetic-or-compare, body-collection-op, body-control, body-disjunction-or-implication, body-parameterized, body-quantifier, field-map, field-other, item-free-fn, item-other, item-spec, item-type, setting-constants, setting-deadlock-checking, setting-invariants-absent, setting-no-model-entries, setting-spec | 1 |
| body-arithmetic-or-compare, body-collection-op, body-control, body-disjunction-or-implication, body-parameterized, body-quantifier, field-map, field-other, item-free-fn, item-other, item-spec, item-type, setting-constants, setting-deadlock-checking, setting-invariants-absent, setting-no-model-entries, setting-spec, setting-temporal-properties | 1 |
| body-arithmetic-or-compare, body-collection-op, body-control, body-disjunction-or-implication, body-parameterized, body-quantifier, field-map, field-seq, item-const-used, item-free-fn, item-type, setting-assumptions, setting-constants, setting-deadlock-checking, setting-fairness, setting-temporal-properties | 1 |
| body-arithmetic-or-compare, body-collection-op, body-control, body-disjunction-or-implication, body-parameterized, body-quantifier, field-map, field-set, item-const-used, item-free-fn, item-other, item-type, setting-assumptions, setting-constants, setting-constraints, setting-deadlock-checking | 1 |
| body-arithmetic-or-compare, body-collection-op, body-control, body-disjunction-or-implication, body-parameterized, body-quantifier, field-map, field-set, item-const-used, item-free-fn, item-type, setting-assumptions, setting-constants, setting-constraints, setting-deadlock-checking | 1 |
| body-arithmetic-or-compare, body-collection-op, body-control, body-disjunction-or-implication, body-parameterized, body-quantifier, field-map, field-set, item-const-used, item-free-fn, item-type, setting-assumptions, setting-constants, setting-fairness, setting-temporal-properties | 1 |
| body-arithmetic-or-compare, body-collection-op, body-control, body-disjunction-or-implication, body-parameterized, body-quantifier, field-map, field-set, item-const-used, item-other, item-type, setting-assumptions, setting-constants, setting-deadlock-checking, setting-invariants-absent | 1 |
| body-arithmetic-or-compare, body-collection-op, body-control, body-disjunction-or-implication, body-parameterized, body-quantifier, field-map, field-set, item-const-used, item-type, setting-constants, setting-deadlock-checking | 1 |
| body-arithmetic-or-compare, body-collection-op, body-control, body-disjunction-or-implication, body-parameterized, body-quantifier, field-map, field-set, item-free-fn, item-type, setting-constants, setting-deadlock-checking | 1 |
| body-arithmetic-or-compare, body-collection-op, body-control, body-disjunction-or-implication, body-parameterized, body-quantifier, field-map, field-set, item-free-fn, item-type, setting-constants, setting-deadlock-checking, setting-symmetry | 1 |
| body-arithmetic-or-compare, body-collection-op, body-control, body-disjunction-or-implication, body-parameterized, body-quantifier, field-map, item-const-used, item-free-fn, item-other, item-spec, item-type, item-use, multi-file-or-based, setting-assumptions, setting-constants, setting-constraints, setting-deadlock-checking, setting-fairness, setting-invariants-absent, setting-refinement | 1 |
| body-arithmetic-or-compare, body-collection-op, body-control, body-disjunction-or-implication, body-parameterized, body-quantifier, field-map, item-const-used, item-free-fn, item-other, item-spec, item-type, item-use, multi-file-or-based, setting-assumptions, setting-constants, setting-constraints, setting-fairness, setting-refinement | 1 |
| body-arithmetic-or-compare, body-collection-op, body-control, body-disjunction-or-implication, body-parameterized, body-quantifier, field-map, item-const-used, item-free-fn, item-other, item-spec, item-type, item-use, multi-file-or-based, setting-constants, setting-invariants-absent, setting-log | 1 |
| body-arithmetic-or-compare, body-collection-op, body-control, body-disjunction-or-implication, body-parameterized, body-quantifier, field-map, item-const-used, item-free-fn, item-other, item-type, setting-assumptions, setting-constants, setting-constraints, setting-fairness, setting-temporal-properties | 1 |
| body-arithmetic-or-compare, body-collection-op, body-control, body-disjunction-or-implication, body-parameterized, body-quantifier, field-map, item-const-used, item-free-fn, item-spec, item-type, item-use, multi-file-or-based, setting-assumptions, setting-constants, setting-no-model-entries, setting-refinement, setting-spec | 1 |
| body-arithmetic-or-compare, body-collection-op, body-control, body-disjunction-or-implication, body-parameterized, body-quantifier, field-map, item-const-used, item-free-fn, item-spec, item-type, item-use, multi-file-or-based, setting-assumptions, setting-constants, setting-no-model-entries, setting-refinement, setting-spec, setting-symmetry | 1 |
| body-arithmetic-or-compare, body-collection-op, body-control, body-disjunction-or-implication, body-parameterized, body-quantifier, field-map, item-const-used, item-free-fn, item-spec, item-type, item-use, multi-file-or-based, setting-assumptions, setting-constants, setting-refinement | 1 |
| body-arithmetic-or-compare, body-collection-op, body-control, body-disjunction-or-implication, body-parameterized, body-quantifier, field-map, item-const-used, item-free-fn, item-type, setting-assumptions, setting-constants | 1 |
| body-arithmetic-or-compare, body-collection-op, body-control, body-disjunction-or-implication, body-parameterized, body-quantifier, field-map, item-const-used, item-free-fn, item-type, setting-assumptions, setting-constants, setting-deadlock-checking, setting-invariants-absent | 1 |
| body-arithmetic-or-compare, body-collection-op, body-control, body-disjunction-or-implication, body-parameterized, body-quantifier, field-map, item-const-used, item-free-fn, item-type, setting-assumptions, setting-constants, setting-fairness, setting-temporal-properties | 1 |
| body-arithmetic-or-compare, body-collection-op, body-control, body-disjunction-or-implication, body-parameterized, body-quantifier, field-map, item-const-used, item-type, model-header-not-plain, multi-file-or-based, setting-constants, setting-expect, setting-invariants-absent, setting-step-properties | 1 |
| body-arithmetic-or-compare, body-collection-op, body-control, body-disjunction-or-implication, body-parameterized, body-quantifier, field-map, item-const-used, item-type, setting-constants, setting-invariants-absent, setting-step-properties | 1 |
| body-arithmetic-or-compare, body-collection-op, body-control, body-disjunction-or-implication, body-parameterized, body-quantifier, field-map, item-free-fn, item-type, setting-assumptions, setting-constants, setting-constraints, setting-deadlock-checking, setting-fairness, setting-step-constraints, setting-temporal-properties | 1 |
| body-arithmetic-or-compare, body-collection-op, body-control, body-disjunction-or-implication, body-parameterized, body-quantifier, field-map, item-free-fn, item-type, setting-constants, setting-constraints, setting-deadlock-checking, setting-fairness, setting-temporal-properties | 1 |
| body-arithmetic-or-compare, body-collection-op, body-control, body-disjunction-or-implication, body-parameterized, body-quantifier, field-seq, field-set, item-const-used, item-type, setting-constants, setting-deadlock-checking, setting-fairness, setting-temporal-properties | 1 |
| body-arithmetic-or-compare, body-collection-op, body-control, body-disjunction-or-implication, body-parameterized, body-quantifier, field-set, item-const-used, item-type, model-header-not-plain, multi-file-or-based, setting-constants, setting-deadlock-checking, setting-expect, setting-symmetry | 1 |
| body-arithmetic-or-compare, body-collection-op, body-control, body-disjunction-or-implication, body-parameterized, body-quantifier, field-set, item-const-used, item-type, setting-constants, setting-deadlock-checking, setting-symmetry | 1 |
| body-arithmetic-or-compare, body-collection-op, body-control, body-disjunction-or-implication, body-parameterized, body-quantifier, item-const-used, item-free-fn, item-type, item-type-unused, setting-constants, setting-constraints, setting-deadlock-checking | 1 |
| body-arithmetic-or-compare, body-collection-op, body-control, body-disjunction-or-implication, body-parameterized, body-quantifier, item-const-used, item-other, item-type, item-type-unused, setting-constants, setting-deadlock-checking, setting-fairness, setting-temporal-properties | 1 |
| body-arithmetic-or-compare, body-collection-op, body-control, body-disjunction-or-implication, body-parameterized, body-quantifier, item-const-used, item-spec, item-type, item-type-unused, item-use, multi-file-or-based, setting-constants, setting-refinement | 1 |
| body-arithmetic-or-compare, body-collection-op, body-control, body-disjunction-or-implication, body-parameterized, body-quantifier, item-free-fn, item-spec, item-type, item-type-unused, item-use, multi-file-or-based, setting-deadlock-checking, setting-no-model-entries, setting-refinement, setting-spec | 1 |
| body-arithmetic-or-compare, body-collection-op, body-control, body-disjunction-or-implication, body-parameterized, body-quantifier, item-spec, item-type, item-type-unused, setting-constants, setting-no-model-entries, setting-spec | 1 |
| body-arithmetic-or-compare, body-collection-op, body-control, body-disjunction-or-implication, body-parameterized, body-quantifier, item-spec, item-type, item-type-unused, setting-deadlock-checking, setting-no-model-entries, setting-spec | 1 |
| body-arithmetic-or-compare, body-collection-op, body-control, body-disjunction-or-implication, body-parameterized, body-quantifier, item-type, item-type-unused, setting-constants | 1 |
| body-arithmetic-or-compare, body-collection-op, body-control, body-disjunction-or-implication, body-parameterized, body-quantifier, item-type, model-header-not-plain, multi-file-or-based, setting-deadlock-checking, setting-invariants-absent, setting-temporal-properties, setting-terminal | 1 |
| body-arithmetic-or-compare, body-collection-op, body-control, body-disjunction-or-implication, body-parameterized, body-quantifier, item-type, setting-deadlock-checking, setting-invariants-absent, setting-terminal | 1 |
| body-arithmetic-or-compare, body-collection-op, body-control, body-disjunction-or-implication, body-quantifier, field-enum-or-named, field-int, field-seq, item-const-used, item-free-fn, item-type, setting-assumptions, setting-constants, setting-deadlock-checking, setting-fairness, setting-temporal-properties | 1 |
| body-arithmetic-or-compare, body-collection-op, body-control, body-disjunction-or-implication, body-quantifier, field-enum-or-named, field-int, item-const-used, item-free-fn, item-spec, item-type, item-type-unused, item-use, multi-file-or-based, setting-constants, setting-fairness, setting-refinement, setting-temporal-properties | 1 |
| body-arithmetic-or-compare, body-collection-op, body-control, body-disjunction-or-implication, body-quantifier, field-map, field-seq, field-set, item-const-used, item-free-fn, item-spec, item-type, setting-constants, setting-deadlock-checking, setting-invariants-absent, setting-no-model-entries, setting-spec, setting-temporal-properties | 1 |
| body-arithmetic-or-compare, body-collection-op, body-control, body-disjunction-or-implication, body-quantifier, field-map, field-set, item-const-used, item-free-fn, item-type, setting-assumptions, setting-constants, setting-deadlock-checking | 1 |
| body-arithmetic-or-compare, body-collection-op, body-control, body-disjunction-or-implication, body-quantifier, field-map, item-const-used, item-free-fn, item-type, setting-assumptions, setting-constants, setting-fairness, setting-temporal-properties | 1 |
| body-arithmetic-or-compare, body-collection-op, body-control, body-disjunction-or-implication, body-quantifier, item-const-used, item-free-fn, item-spec, item-type, item-type-unused, item-use, multi-file-or-based, setting-constants, setting-deadlock-checking, setting-fairness, setting-refinement, setting-temporal-properties | 1 |
| body-arithmetic-or-compare, body-collection-op, body-control, body-disjunction-or-implication, body-quantifier, item-const-used, item-free-fn, item-spec, item-type, item-type-unused, item-use, multi-file-or-based, setting-constants, setting-no-model-entries, setting-refinement, setting-spec, setting-temporal-properties | 1 |
| body-arithmetic-or-compare, body-collection-op, body-control, body-parameterized, body-quantifier, field-enum-or-named, field-int, field-other, item-const-used, item-free-fn, item-type, setting-assumptions, setting-constants, setting-deadlock-checking, setting-invariants-absent, setting-temporal-properties | 1 |
| body-arithmetic-or-compare, body-collection-op, body-control, body-parameterized, body-quantifier, field-enum-or-named, field-int, field-seq, item-const-used, item-free-fn, item-type, setting-assumptions, setting-constants, setting-fairness | 1 |
| body-arithmetic-or-compare, body-collection-op, body-control, body-parameterized, body-quantifier, field-enum-or-named, field-map, field-option, item-const-used, item-free-fn, item-type, item-type-unused, setting-constants, setting-constraints, setting-deadlock-checking, setting-fairness, setting-temporal-properties | 1 |
| body-arithmetic-or-compare, body-collection-op, body-control, body-parameterized, body-quantifier, field-enum-or-named, field-map, field-seq, field-set, item-free-fn, item-spec, item-type, item-use, multi-file-or-based, setting-constants, setting-deadlock-checking, setting-fairness, setting-refinement | 1 |
| body-arithmetic-or-compare, body-collection-op, body-control, body-parameterized, body-quantifier, field-enum-or-named, field-map, field-set, item-other, item-type, setting-constants, setting-deadlock-checking | 1 |
| body-arithmetic-or-compare, body-collection-op, body-control, body-parameterized, body-quantifier, field-enum-or-named, field-map, item-const-used, item-free-fn, item-type, setting-assumptions, setting-constants, setting-deadlock-checking, setting-fairness, setting-temporal-properties | 1 |
| body-arithmetic-or-compare, body-collection-op, body-control, body-parameterized, body-quantifier, field-enum-or-named, field-map, item-const-used, item-free-fn, item-type, setting-constants, setting-deadlock-checking | 1 |
| body-arithmetic-or-compare, body-collection-op, body-control, body-parameterized, body-quantifier, field-enum-or-named, field-other, field-seq, item-const-used, item-free-fn, item-type, setting-constants, setting-constraints, setting-deadlock-checking, setting-invariants-absent | 1 |
| body-arithmetic-or-compare, body-collection-op, body-control, body-parameterized, body-quantifier, field-enum-or-named, field-other, item-type, setting-constants, setting-deadlock-checking, setting-invariants-absent | 1 |
| body-arithmetic-or-compare, body-collection-op, body-control, body-parameterized, body-quantifier, field-enum-or-named, field-seq, field-set, item-const-used, item-free-fn, item-type, setting-assumptions, setting-constants, setting-deadlock-checking, setting-fairness, setting-temporal-properties | 1 |
| body-arithmetic-or-compare, body-collection-op, body-control, body-parameterized, body-quantifier, field-enum-or-named, field-seq, item-const-used, item-spec, item-type, item-use, multi-file-or-based, setting-constants, setting-constraints, setting-deadlock-checking, setting-fairness, setting-invariants-absent, setting-refinement, setting-temporal-properties | 1 |
| body-arithmetic-or-compare, body-collection-op, body-control, body-parameterized, body-quantifier, field-enum-or-named, item-spec, item-type, setting-constants, setting-deadlock-checking, setting-invariants-absent, setting-no-model-entries, setting-spec | 1 |
| body-arithmetic-or-compare, body-collection-op, body-control, body-parameterized, body-quantifier, field-int, field-map, item-const-used, item-free-fn, item-other, item-type, setting-constants, setting-constraints, setting-fairness, setting-temporal-properties | 1 |
| body-arithmetic-or-compare, body-collection-op, body-control, body-parameterized, body-quantifier, field-map, field-other, field-set, item-const-used, item-free-fn, item-other, item-type, setting-assumptions, setting-constants, setting-deadlock-checking, setting-fairness, setting-temporal-properties | 1 |
| body-arithmetic-or-compare, body-collection-op, body-control, body-parameterized, body-quantifier, field-map, field-other, item-const-used, item-free-fn, item-other, item-type, setting-assumptions, setting-constants, setting-deadlock-checking, setting-fairness, setting-temporal-properties | 1 |
| body-arithmetic-or-compare, body-collection-op, body-control, body-parameterized, body-quantifier, field-map, field-seq, item-free-fn, item-spec, item-type, item-use, multi-file-or-based, setting-constants, setting-deadlock-checking, setting-invariants-absent, setting-no-model-entries, setting-refinement, setting-spec | 1 |
| body-arithmetic-or-compare, body-collection-op, body-control, body-parameterized, body-quantifier, field-map, field-seq, item-free-fn, item-spec, item-type, item-use, multi-file-or-based, setting-constants, setting-deadlock-checking, setting-no-model-entries, setting-spec, setting-temporal-properties | 1 |
| body-arithmetic-or-compare, body-collection-op, body-control, body-parameterized, body-quantifier, field-map, field-set, item-const-used, item-free-fn, item-other, item-type, setting-assumptions, setting-constants, setting-deadlock-checking | 1 |
| body-arithmetic-or-compare, body-collection-op, body-control, body-parameterized, body-quantifier, field-map, field-set, item-const-used, item-free-fn, item-spec, item-type, item-type-unused, item-use, multi-file-or-based, setting-assumptions, setting-constants, setting-deadlock-checking, setting-fairness, setting-refinement | 1 |
| body-arithmetic-or-compare, body-collection-op, body-control, body-parameterized, body-quantifier, field-map, field-set, item-const-used, item-free-fn, item-type, setting-assumptions, setting-constants, setting-deadlock-checking, setting-fairness, setting-temporal-properties | 1 |
| body-arithmetic-or-compare, body-collection-op, body-control, body-parameterized, body-quantifier, field-map, field-set, item-const-used, item-free-fn, item-type, setting-assumptions, setting-constants, setting-deadlock-checking, setting-invariants-absent | 1 |
| body-arithmetic-or-compare, body-collection-op, body-control, body-parameterized, body-quantifier, field-map, field-set, item-const-used, item-other, item-type, setting-assumptions, setting-constants, setting-deadlock-checking, setting-fairness, setting-temporal-properties | 1 |
| body-arithmetic-or-compare, body-collection-op, body-control, body-parameterized, body-quantifier, field-map, field-set, item-const-used, item-other, item-type, setting-assumptions, setting-constants, setting-deadlock-checking, setting-temporal-properties | 1 |
| body-arithmetic-or-compare, body-collection-op, body-control, body-parameterized, body-quantifier, field-map, item-const-used, item-free-fn, item-other, item-spec, item-type, setting-assumptions, setting-constants, setting-constraints, setting-deadlock-checking, setting-no-model-entries, setting-spec, setting-temporal-properties | 1 |
| body-arithmetic-or-compare, body-collection-op, body-control, body-parameterized, body-quantifier, field-map, item-const-used, item-free-fn, item-other, item-spec, item-type, setting-assumptions, setting-constants, setting-deadlock-checking, setting-no-model-entries, setting-spec, setting-temporal-properties | 1 |
| body-arithmetic-or-compare, body-collection-op, body-control, body-parameterized, body-quantifier, field-map, item-const-used, item-free-fn, item-type, setting-assumptions, setting-constants, setting-deadlock-checking | 1 |
| body-arithmetic-or-compare, body-collection-op, body-control, body-parameterized, body-quantifier, field-map, item-const-used, item-free-fn, item-type, setting-assumptions, setting-constants, setting-fairness, setting-invariants-absent, setting-temporal-properties | 1 |
| body-arithmetic-or-compare, body-collection-op, body-control, body-parameterized, body-quantifier, field-map, item-spec, item-type, setting-constants, setting-deadlock-checking, setting-no-model-entries, setting-spec, setting-temporal-properties | 1 |
| body-arithmetic-or-compare, body-collection-op, body-control, body-parameterized, body-quantifier, field-other, setting-deadlock-checking, setting-fairness, setting-invariants-absent, setting-temporal-properties | 1 |
| body-arithmetic-or-compare, body-collection-op, body-control, body-parameterized, body-quantifier, field-other, setting-deadlock-checking, setting-invariants-absent | 1 |
| body-arithmetic-or-compare, body-collection-op, body-control, body-parameterized, body-quantifier, field-other, setting-deadlock-checking, setting-invariants-absent, setting-step-properties | 1 |
| body-arithmetic-or-compare, body-collection-op, body-control, body-parameterized, body-quantifier, item-const-used, item-free-fn, item-spec, item-type, setting-constants, setting-deadlock-checking, setting-invariants-absent, setting-no-model-entries, setting-spec | 1 |
| body-arithmetic-or-compare, body-collection-op, body-control, body-parameterized, body-quantifier, item-const-used, item-free-fn, item-spec, item-type-unused, setting-constants, setting-deadlock-checking, setting-no-model-entries, setting-spec, setting-step-properties | 1 |
| body-arithmetic-or-compare, body-collection-op, body-control, body-parameterized, body-quantifier, item-const-used, item-spec, item-type, item-type-unused, setting-constants, setting-deadlock-checking, setting-invariants-absent, setting-no-model-entries, setting-spec, setting-step-properties | 1 |
| body-arithmetic-or-compare, body-collection-op, body-control, body-parameterized, body-quantifier, item-free-fn, item-spec, item-type, item-type-unused, item-use, multi-file-or-based, setting-invariants-absent, setting-no-model-entries, setting-refinement, setting-spec | 1 |
| body-arithmetic-or-compare, body-collection-op, body-control, body-parameterized, body-quantifier, item-free-fn, item-type, setting-constants, setting-deadlock-checking, setting-invariants-absent | 1 |
| body-arithmetic-or-compare, body-collection-op, body-control, body-parameterized, body-quantifier, item-type, item-type-unused, setting-constants, setting-deadlock-checking, setting-fairness | 1 |
| body-arithmetic-or-compare, body-collection-op, body-control, body-parameterized, body-quantifier, item-type, item-type-unused, setting-constants, setting-deadlock-checking, setting-fairness, setting-temporal-properties | 1 |
| body-arithmetic-or-compare, body-collection-op, body-control, body-quantifier, field-enum-or-named, field-int, field-seq, item-const-used, item-free-fn, item-type, setting-assumptions, setting-constants, setting-constraints, setting-deadlock-checking | 1 |
| body-arithmetic-or-compare, body-collection-op, body-control, body-quantifier, field-enum-or-named, field-other, item-type, setting-constants, setting-deadlock-checking, setting-invariants-absent | 1 |
| body-arithmetic-or-compare, body-collection-op, body-control, body-quantifier, field-enum-or-named, field-set, item-const-used, item-free-fn, item-type, setting-assumptions, setting-constants, setting-deadlock-checking, setting-fairness, setting-temporal-properties | 1 |
| body-arithmetic-or-compare, body-collection-op, body-control, body-quantifier, field-enum-or-named, item-const-used, item-type, setting-constants, setting-invariants-absent, setting-temporal-properties | 1 |
| body-arithmetic-or-compare, body-collection-op, body-control, body-quantifier, field-int, setting-deadlock-checking | 1 |
| body-arithmetic-or-compare, body-collection-op, body-control, body-quantifier, field-set, item-const-used, item-free-fn, item-type, setting-assumptions, setting-constants | 1 |
| body-arithmetic-or-compare, body-collection-op, body-control, body-quantifier, field-set, item-const-used, item-other, setting-deadlock-checking | 1 |
| body-arithmetic-or-compare, body-collection-op, body-control, body-quantifier, field-set, item-free-fn, item-spec, item-type, setting-assumptions, setting-constants | 1 |
| body-arithmetic-or-compare, body-collection-op, body-control, body-quantifier, field-set, item-free-fn, item-spec, item-type, setting-assumptions, setting-constants, setting-fairness, setting-temporal-properties | 1 |
| body-arithmetic-or-compare, body-collection-op, body-control, body-quantifier, field-set, item-free-fn, item-spec, item-type, setting-assumptions, setting-constants, setting-no-model-entries, setting-spec | 1 |
| body-arithmetic-or-compare, body-collection-op, body-control, body-quantifier, item-const-used, item-free-fn, item-spec, item-type, item-type-unused, setting-constants, setting-deadlock-checking, setting-no-model-entries, setting-spec, setting-temporal-properties | 1 |
| body-arithmetic-or-compare, body-collection-op, body-control, body-quantifier, item-spec, item-type, item-type-unused, setting-invariants-absent, setting-no-model-entries, setting-spec | 1 |
| body-arithmetic-or-compare, body-collection-op, body-quantifier, field-int, field-map, item-const-used, item-free-fn, item-type, setting-assumptions, setting-constants, setting-deadlock-checking | 1 |
| body-arithmetic-or-compare, body-control, body-disjunction-or-implication, body-parameterized, body-quantifier, field-enum-or-named, field-int, item-const-used, item-type, model-header-not-plain, multi-file-or-based, setting-constants, setting-step-properties | 1 |
| body-arithmetic-or-compare, body-control, body-disjunction-or-implication, body-parameterized, body-quantifier, field-enum-or-named, field-int, item-const-used, item-type, setting-constants, setting-step-properties | 1 |
| body-arithmetic-or-compare, body-control, body-disjunction-or-implication, body-parameterized, body-quantifier, field-int, model-header-not-plain, multi-file-or-based, setting-expect, setting-fairness, setting-invariants-absent, setting-temporal-properties | 1 |
| body-arithmetic-or-compare, body-control, body-disjunction-or-implication, body-parameterized, body-quantifier, field-int, model-header-not-plain, multi-file-or-based, setting-fairness, setting-invariants-absent, setting-temporal-properties | 1 |
| body-arithmetic-or-compare, body-control, body-disjunction-or-implication, body-parameterized, body-quantifier, field-int, model-header-not-plain, multi-file-or-based, setting-invariants-absent, setting-temporal-properties | 1 |
| body-arithmetic-or-compare, body-control, body-disjunction-or-implication, body-parameterized, body-quantifier, field-int, setting-invariants-absent | 1 |
| body-arithmetic-or-compare, body-control, body-disjunction-or-implication, body-parameterized, body-quantifier, item-type, item-type-unused, model-header-not-plain, multi-file-or-based, setting-deadlock-checking, setting-invariants-absent, setting-step-properties, setting-temporal-properties, setting-terminal | 1 |
| body-arithmetic-or-compare, body-control, body-disjunction-or-implication, body-parameterized, body-quantifier, item-type, item-type-unused, setting-deadlock-checking, setting-invariants-absent, setting-step-properties, setting-terminal | 1 |
| body-arithmetic-or-compare, body-control, body-disjunction-or-implication, body-quantifier, field-enum-or-named, item-type, model-header-not-plain, multi-file-or-based, setting-constants, setting-deadlock-checking, setting-expect, setting-invariants-absent, setting-temporal-properties | 1 |
| body-arithmetic-or-compare, body-control, body-disjunction-or-implication, body-quantifier, field-enum-or-named, item-type, setting-constants, setting-deadlock-checking, setting-invariants-absent, setting-temporal-properties | 1 |
| body-arithmetic-or-compare, body-control, body-disjunction-or-implication, body-quantifier, item-type-unused, model-header-not-plain, multi-file-or-based, setting-deadlock-checking, setting-invariants-absent, setting-temporal-properties | 1 |
| body-arithmetic-or-compare, body-control, body-parameterized, field-other, item-const-used, model-header-not-plain, multi-file-or-based, setting-constants, setting-deadlock-checking, setting-expect, setting-invariants-absent, setting-step-properties, setting-terminal | 1 |
| body-arithmetic-or-compare, body-control, body-parameterized, field-other, item-const-used, setting-constants, setting-deadlock-checking, setting-invariants-absent, setting-step-properties, setting-terminal | 1 |
| body-arithmetic-or-compare, body-control, body-quantifier, field-int, item-const-used, item-free-fn, model-header-not-plain, multi-file-or-based, setting-assumptions, setting-constants, setting-expect, setting-inductive | 1 |
| body-arithmetic-or-compare, body-control, body-quantifier, field-int, item-const-used, item-free-fn, setting-assumptions, setting-constants, setting-inductive | 1 |
| body-arithmetic-or-compare, body-control, body-quantifier, field-int, item-const-used, model-header-not-plain, multi-file-or-based, setting-constants, setting-expect, setting-inductive | 1 |
| body-arithmetic-or-compare, body-control, body-quantifier, field-int, item-const-used, setting-constants, setting-inductive | 1 |
| body-arithmetic-or-compare, body-control, body-quantifier, field-other, item-const-used, model-header-not-plain, multi-file-or-based, setting-constants, setting-deadlock-checking, setting-expect, setting-hidden, setting-invariants-absent, setting-temporal-properties, setting-terminal | 1 |
| body-arithmetic-or-compare, body-control, body-quantifier, field-other, item-const-used, setting-constants, setting-deadlock-checking, setting-hidden, setting-invariants-absent, setting-terminal | 1 |
| body-arithmetic-or-compare, body-control, body-quantifier, field-other, item-free-fn, setting-deadlock-checking | 1 |
| body-arithmetic-or-compare, body-control, body-quantifier, item-type-unused, model-header-not-plain, multi-file-or-based, setting-deadlock-checking, setting-expect, setting-fairness, setting-invariants-absent, setting-temporal-properties, setting-terminal | 1 |
| body-arithmetic-or-compare, body-control, body-quantifier, item-type-unused, setting-deadlock-checking, setting-fairness, setting-invariants-absent, setting-temporal-properties, setting-terminal | 1 |
| body-arithmetic-or-compare, body-control, field-other | 1 |
| body-arithmetic-or-compare, body-control, field-other, model-header-not-plain, multi-file-or-based, setting-expect | 1 |
| body-collection-op, body-control, body-quantifier, item-const-used, model-header-not-plain, multi-file-or-based, setting-constants, setting-deadlock-checking, setting-expect, setting-invariants-absent, setting-temporal-properties | 1 |
| body-collection-op, body-control, body-quantifier, item-const-used, setting-constants, setting-deadlock-checking, setting-invariants-absent, setting-temporal-properties | 1 |
| item-const-used, item-free-fn, item-type, item-type-unused, setting-assumptions, setting-constants, setting-deadlock-checking, setting-invariants-absent, setting-no-model-entries | 1 |
| item-free-fn, item-type, setting-assumptions, setting-constants, setting-deadlock-checking, setting-invariants-absent, setting-no-model-entries | 1 |
| item-free-fn, item-type, setting-assumptions, setting-deadlock-checking, setting-invariants-absent, setting-no-model-entries | 1 |

## Measure and blocker definitions

    exact.b0  Eligible under the frozen static B0 rule (eligibility.py, rule.md)
    opportunities.b0-minus-harmless  Estimated: identities whose only blockers are harmless declarations (HARMLESS set)
    opportunities.b0-plus-deadlock  Estimated: only blockers are deadlock checking plus harmless ones
    opportunities.b0-plus-enum-fields  Estimated: only blockers are named-type fields plus harmless ones; needs finite enums
    opportunities.b0-plus-fairness  Estimated: only blockers are fairness plus harmless ones
    opportunities.b0-plus-int-fields  Estimated: only blockers are int fields plus harmless ones; needs Int fields and arithmetic support
    opportunities.b0-plus-quantification  Estimated: only blockers are quantifier bodies plus harmless ones
    opportunities.b1-language-surface  Estimated: blockers all lie in the data and expression surface (fields, enums, constants, bodies, declarations, deadlock), with no assumptions, fairness, temporal, refinement, step, symmetry, inductive or other checking setting
    blockers.body-arithmetic-or-compare  A body uses arithmetic or comparison operators
    blockers.body-collection-op  A body builds or queries a collection (Set, Map, Seq, method call, index)
    blockers.body-control  A body uses if, match, let or require
    blockers.body-disjunction-or-implication  A body uses || or =>
    blockers.body-parameterized  A member takes parameters or an action takes an argument
    blockers.body-quantifier  A body uses a quantifier (all, any, exists, choose, for)
    blockers.fairness-strict-admission  Blocked by fairness at strict admission per the external 104-identity inventory (explicit fairness setting or fairness derived from the model); current snapshot only
    blockers.field-enum-or-named  Record field of a named (enum or record) type
    blockers.field-int  Record field of Int or Nat type
    blockers.field-map  Record field of Map type
    blockers.field-option  Record field of Option type
    blockers.field-other  Record field of another type
    blockers.field-seq  Record field of Seq type
    blockers.field-set  Record field of Set type
    blockers.item-const-unused  Extra const item that nothing in the file refers to
    blockers.item-const-used  Extra const item that the file refers to elsewhere
    blockers.item-enum  Extra enum item
    blockers.item-free-fn  Extra free fn item
    blockers.item-other  Extra item of another kind, or record or impl shape outside B0
    blockers.item-spec  Extra spec item
    blockers.item-trait  Extra trait item
    blockers.item-type  Extra type item
    blockers.item-type-unused  Extra type item that nothing in the file refers to
    blockers.item-use  Extra use item
    blockers.model-header-not-plain  No parsed file declares an unbased model with the selected name, or the identity has a base chain
    blockers.multi-file-or-based  Import graph is not the entry alone, or the model has a base chain
    blockers.other-body-form  A body fails the Reads rule for a reason the catalog does not name
    blockers.record-derive  derive attribute on the record
    blockers.setting-assumptions  assumptions setting present
    blockers.setting-constants  model binds constants or domains (Const, Atoms or Type entries)
    blockers.setting-constraints  constraints setting present
    blockers.setting-deadlock-checking  deadlock setting absent or not false
    blockers.setting-expect  expect setting, which records an expected verdict and adds no check
    blockers.setting-extra-settings  model sets something besides init, next, invariants, deadlock
    blockers.setting-fairness  fairness setting present
    blockers.setting-hidden  hidden setting present
    blockers.setting-inductive  inductive setting present
    blockers.setting-invariants-absent  model has no invariants setting
    blockers.setting-invariants-shape  invariants setting is an explicit empty list or has an entry that is not Record::member
    blockers.setting-log  log setting present
    blockers.setting-no-model-entries  inventory has no init or next setting
    blockers.setting-rankings  rankings setting present
    blockers.setting-refinement  refines setting present
    blockers.setting-spec  spec setting present
    blockers.setting-step-constraints  step_constraints setting present
    blockers.setting-step-properties  step_properties setting present
    blockers.setting-symmetry  symmetry setting present
    blockers.setting-temporal-properties  properties setting present
    blockers.setting-terminal  terminal setting present
    blockers.unparsed-file  A graph file does not tokenize or parse at item level

## Limits of the analysis

    Blockers are static facts about syntax and the #586 inventory; they say nothing about resource use or about the installed route.
    Blocker completeness is relative to this catalog. Unnamed constructs appear as other-body-form or item-other.
    An opportunity is true when every blocker present lies in its extension set plus harmless; this does not imply the extension is implementable, only an upper bound under that assumption.
    fairness-strict-admission is external engine-derived data for the current snapshot only; setting-fairness is the static inventory setting. The pinned snapshot has no strict-admission data, so its fairness blocker is the setting alone and may undercount.
    Body scans are token based and run over the whole graph, so a blocker in an unused member is still reported.
