# Language coverage of the experimental source checker

**Provisional pilot on 2026-12-27 at [`2687d745a`](https://github.com/vrai-lang/vrai/tree/2687d745abe77e86f1a1c9ff54b3692c301113a0).** Reviews of the measured revision and harness are pending. No current coverage or proof credit.

Each checked cell requires both a complete proof and a checked counterexample to the same duty. Counts describe fixed examples only. Each link below opens the pair and its first blocker.

| Set | Area | Checked / catalogued | Unsupported | Partial | Resource | Unknown | Untested | Examples |
|---|---|---:|---:|---:|---:|---:|---:|---|
| Core | Actions | 1 / 21 | 0 | 0 | 0 | 0 | 20 | [step.change](#stepchange) (checked) |
| Core | Declarations | 0 / 24 | 0 | 0 | 0 | 0 | 24 |  |
| Core | Expressions | 0 / 48 | 0 | 0 | 0 | 0 | 48 |  |
| Core | Imports | 0 / 8 | 0 | 0 | 0 | 0 | 8 |  |
| Core | Library | 1 / 106 | 0 | 0 | 0 | 0 | 105 | [option.present](#optionpresent) (checked) |
| Core | Numbers | 0 / 65 | 0 | 0 | 0 | 0 | 65 |  |
| Core | Operators | 0 / 29 | 0 | 0 | 0 | 0 | 29 |  |
| Core | Patterns | 0 / 17 | 0 | 0 | 0 | 0 | 17 |  |
| Core | Settings | 0 / 37 | 1 | 0 | 0 | 0 | 36 | [constraint.edge](#constraintedge) (unsupported) |
| Core | Temporal | 1 / 52 | 0 | 2 | 0 | 0 | 49 | [branch.recover](#branchrecover) (checked), [chance.retry](#chanceretry) (partial), [fair.property](#fairproperty) (partial) |
| Core | Types | 0 / 27 | 0 | 0 | 0 | 0 | 27 |  |
| Extensions | Flagged | 0 / 8 | 0 | 0 | 0 | 0 | 8 |  |
| Combinations | Interactions | 0 / 11 | 0 | 1 | 0 | 0 | 10 | [fair.moves](#fairmoves) (partial) |

## Inventory v1

All 599 extracted symbols mapped, 0 unclassified within the scan. 89 crosswalk entries are excluded (internal representations, test plumbing or grouping nodes). Every [catalog](../../ci/language_coverage/catalog.tsv) entry outside the seven pairs and exclusions is untested. Lowering-only forms and combinations remain a partial inventory. No language-wide percentage.

See the [method and exclusions](../../ci/language_coverage/README.md) and [compact evidence](../../ci/language_coverage/evidence.json). The examples vary context, with source declarations only. No Pipeline, discovery, scale, every-size or fixed-corpus credit. The [fragment census](https://github.com/vrai-lang/vrai/issues/606) measures eligibility separately.

## Paired requests

The Rust columns show default and experimental lowering, then the ordinary checker. The last column names the experimental certificate engine and any exclusions. A projection leaves the row open. Witnesses below describe source dependence, not translation proofs.

### option.present

**checked**. Option.is_some in an invariant (`State::present`). Both duties answered.

0 → 1 → 0 yields Some(0), Some(1). Jumping to 2 yields None.

| Source | Rust default / experimental | Ordinary | f0 |
|---|---|---|---|
| [`option`](../../ci/language_coverage/pilot.spock#L21) | yes / yes | ok | verified-full · induction [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |
| [`absent`](../../ci/language_coverage/pilot.spock#L26) | yes / yes | invariant | refuted · finite [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |

### step.change

**checked**. Changing step property (`State::unit`). Both duties answered.

0 → 1 → 0 satisfies the step equation in both directions. 0 → 2 breaks it on a changing edge.

| Source | Rust default / experimental | Ordinary | f0 |
|---|---|---|---|
| [`step`](../../ci/language_coverage/pilot.spock#L28) | yes / yes | ok | verified-full · induction [`StepStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/StepStatementV11.lean) |
| [`skip`](../../ci/language_coverage/pilot.spock#L33) | yes / yes | step_property | refuted · finite [`StepStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/StepStatementV11.lean) |

### constraint.edge

**unsupported**. Invariant at a constrained boundary (`State::wider`). The checker cannot certify a violation at an excluded successor.

Counting through 1 still checks excluded successor 2. Admitting 2 makes 3 the excluded successor and breaks wider.

| Source | Rust default / experimental | Ordinary | f0 |
|---|---|---|---|
| [`boundary`](../../ci/language_coverage/pilot.spock#L35) | yes / yes | ok | verified-full-constrained · finite [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) · under `constraints@2` |
| [`beyond`](../../ci/language_coverage/pilot.spock#L41) | yes / yes | invariant | unverified · no certificate · under `constraints@2` |

### fair.property

**partial**. Fairness function requested as a property (`State::schedule`). The checker selected no temporal certificate for the fairness request.

The toggle is always enabled. Weak fairness excludes stuttering at 0 forever. Removing the assumption admits that run.

| Source | Rust default / experimental | Ordinary | f0 |
|---|---|---|---|
| [`fair`](../../ci/language_coverage/pilot.spock#L43) | yes / yes | ok | verified-projected · finite [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) · omitted `fairness@2`, `properties@3` |
| [`unfair`](../../ci/language_coverage/pilot.spock#L49) | yes / yes | property | verified-projected · finite [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) · omitted `properties@2` |

### branch.recover

**checked**. Always a possible route to recovery (`State::routes_exist`). Both duties answered.

Every site can reach Serving. Making StandbySync a sink strands the path from PrimaryDown even though direct service remains possible.

| Source | Rust default / experimental | Ordinary | f0 |
|---|---|---|---|
| [`every_site_recoverable`](../../spock/examples/recovery_routes.spock#L26) | yes / yes | ok | verified-full · finite [`BranchStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/BranchStatementV11.lean) |
| [`every_site_recoverable`](../../ci/language_coverage/stranded.spock#L20) | yes / yes | property | refuted · finite [`BranchStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/BranchStatementV11.lean) |

### chance.retry

**partial**. Almost sure eventual delivery under scheduling (`State::delivery_guaranteed`). Delivery proved and refuted as requested. Test-only expect@4 remains outside the negative claim.

Each retry can deliver. Infinite misses have probability zero. A scheduler allowed to refuse can stay undelivered forever.

| Source | Rust default / experimental | Ordinary | f0 |
|---|---|---|---|
| [`fair_coin`](../../spock/examples/retry_delivery.spock#L28) | yes / yes | ok | verified-full · finite [`ProbStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/ProbStatementV11.lean) |
| [`scheduler_can_refuse`](../../spock/examples/retry_delivery.spock#L36) | yes / yes | property | refuted · finite [`ProbStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/ProbStatementV11.lean) · omitted `expect@4` |

### fair.moves

**partial**. Quantified two-state recurrence under weak fairness (`State::moves`). The binder contains a step predicate.

Fair toggling leaves both 0 and 1 infinitely often. Fair jumps between 0 and 2 never leave 1 because they never visit it.

| Source | Rust default / experimental | Ordinary | f0 |
|---|---|---|---|
| [`moving`](../../ci/language_coverage/pilot.spock#L55) | yes / yes | ok | verified-projected · finite [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) · omitted `fairness@2`, `properties@3` |
| [`missing`](../../ci/language_coverage/pilot.spock#L61) | yes / yes | property | verified-projected · finite [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) · omitted `fairness@2`, `properties@3` |
