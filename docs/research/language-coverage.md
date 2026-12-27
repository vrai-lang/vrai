# Language coverage of the experimental source checker

**Provisional Boat diagnostics on 2026-12-27 at [`e5c9aae1d`](https://github.com/vrai-lang/vrai/tree/e5c9aae1d10b2caa93b636ce74f99bea58b6232a).** Reviews of the measured revision and harness are pending. No current coverage or proof credit.

Checked / catalogued by set · Combinations 2/13 · Core 77/434 · Extensions 1/8.

Each checked cell requires both a complete proof and a checked counterexample to the same duty. Counts describe fixed examples only. Each link below opens the pair and its first blocker.

| Set | Area | Checked / catalogued | Unsupported | Partial | Resource | Unknown | Untested | Examples |
|---|---|---:|---:|---:|---:|---:|---:|---|
| Core | Actions | 2 / 21 | 0 | 0 | 0 | 0 | 19 | [Stmt.Let](#stmtlet) (checked), [step.change](#stepchange) (checked) |
| Core | Declarations | 1 / 24 | 0 | 0 | 0 | 0 | 23 | [Item.Const](#itemconst) (checked) |
| Core | Expressions | 26 / 48 | 0 | 0 | 0 | 0 | 22 | [Domain.In](#domainin) (checked), [Domain.Seq](#domainseq) (checked), [Domain.Type](#domaintype) (checked), [ExprKind.BitVec](#exprkindbitvec) (checked), [ExprKind.Component](#exprkindcomponent) (checked), [ExprKind.Field](#exprkindfield) (checked), [ExprKind.If](#exprkindif) (checked), [ExprKind.Index](#exprkindindex) (checked), [ExprKind.Map](#exprkindmap) (checked), [ExprKind.Rational](#exprkindrational) (checked), [ExprKind.SelfValue](#exprkindselfvalue) (checked), [ExprKind.Seq](#exprkindseq) (checked), [ExprKind.SeqOf](#exprkindseqof) (checked), [ExprKind.Set](#exprkindset) (checked), [ExprKind.SetOf](#exprkindsetof) (checked), [ExprKind.Struct](#exprkindstruct) (checked), [ExprKind.Tuple](#exprkindtuple) (checked), [PathStep.Field](#pathstepfield) (checked), [PathStep.Index](#pathstepindex) (checked), [Quant.All](#quantall) (checked), [Quant.Choose](#quantchoose) (checked), [Quant.Exists](#quantexists) (checked), [Quant.Sum](#quantsum) (checked), [filtered-comprehension](#filtered-comprehension) (checked), [shorthand](#shorthand) (checked), [spread](#spread) (checked) |
| Core | Imports | 1 / 8 | 0 | 0 | 0 | 0 | 7 | [UseImports.Path](#useimportspath) (checked) |
| Core | Library | 31 / 106 | 0 | 0 | 0 | 0 | 75 | [Builtin.HasKey](#builtinhaskey) (checked), [Builtin.Keys](#builtinkeys) (checked), [Builtin.Max](#builtinmax) (checked), [Builtin.Min](#builtinmin) (checked), [Builtin.Remove](#builtinremove) (checked), [Builtin.Subsets](#builtinsubsets) (checked), [Builtin.UnionAll](#builtinunionall) (checked), [RationalOp.Mul](#rationalopmul) (checked), [map.is_empty](#mapis_empty) (checked), [map.len](#maplen) (checked), [map.update](#mapupdate) (checked), [method.map.all](#methodmapall) (checked), [method.map.any](#methodmapany) (checked), [method.map.filter](#methodmapfilter) (checked), [method.map.map_values](#methodmapmap_values) (checked), [method.set.all](#methodsetall) (checked), [method.set.any](#methodsetany) (checked), [method.set.closure](#methodsetclosure) (checked), [method.set.count](#methodsetcount) (checked), [method.set.domain](#methodsetdomain) (checked), [method.set.filter](#methodsetfilter) (checked), [method.set.flat_map](#methodsetflat_map) (checked), [method.set.join](#methodsetjoin) (checked), [method.set.map](#methodsetmap) (checked), [method.set.range](#methodsetrange) (checked), [method.set.rclosure](#methodsetrclosure) (checked), [method.set.reachable](#methodsetreachable) (checked), [method.set.transpose](#methodsettranspose) (checked), [option.present](#optionpresent) (checked), [set.is_empty](#setis_empty) (checked), [set.len](#setlen) (checked) |
| Core | Numbers | 1 / 65 | 0 | 0 | 0 | 0 | 64 | [ArithMode.Wrapping](#arithmodewrapping) (checked) |
| Core | Operators | 3 / 29 | 0 | 0 | 0 | 0 | 26 | [BinaryOp.Div](#binaryopdiv) (checked), [BinaryOp.Mul](#binaryopmul) (checked), [BinaryOp.Rem](#binaryoprem) (checked) |
| Core | Patterns | 2 / 17 | 0 | 0 | 0 | 0 | 15 | [PatternKind.BitVec](#patternkindbitvec) (checked), [PatternKind.Int](#patternkindint) (checked) |
| Core | Settings | 6 / 37 | 1 | 0 | 0 | 0 | 30 | [ModelEntry.Const](#modelentryconst) (checked), [ModelEntry.Spec](#modelentryspec) (checked), [constraint.edge](#constraintedge) (unsupported), [model.extension](#modelextension) (checked), [setting.init](#settinginit) (checked), [setting.invariants](#settinginvariants) (checked), [setting.next](#settingnext) (checked) |
| Core | Temporal | 1 / 52 | 0 | 2 | 0 | 0 | 49 | [branch.recover](#branchrecover) (checked), [chance.retry](#chanceretry) (partial), [fair.property](#fairproperty) (partial) |
| Core | Types | 3 / 27 | 0 | 0 | 0 | 0 | 24 | [Type.Tuple](#typetuple) (checked), [TypeDef.Alias](#typedefalias) (checked), [TypeExprKind.Path](#typeexprkindpath) (checked) |
| Extensions | Flagged | 1 / 8 | 0 | 0 | 0 | 0 | 7 | [flag.experimental-struct-lets](#flagexperimental-struct-lets) (checked) |
| Combinations | Interactions | 2 / 13 | 0 | 1 | 0 | 0 | 10 | [constrained.fair.visits](#constrainedfairvisits) (checked), [fair.moves](#fairmoves) (partial), [fair.visits](#fairvisits) (checked) |

## Changes on common IDs

No cleared reference yet. Comparison uses the provisional pilot of 2026-12-27 at `2687d745a`. Both observations are historical. Neither establishes coverage of a later head.

378 unchanged. Added IDs constrained.fair.visits, fair.visits.
Retired IDs none.
Lost checked pairs none.

- untested → checked (75) · ArithMode.Wrapping, BinaryOp.Div, BinaryOp.Mul, BinaryOp.Rem, Builtin.HasKey, Builtin.Keys, Builtin.Max, Builtin.Min, Builtin.Remove, Builtin.Subsets, Builtin.UnionAll, Domain.In, Domain.Seq, Domain.Type, ExprKind.BitVec, ExprKind.Component, ExprKind.Field, ExprKind.If, ExprKind.Index, ExprKind.Map, ExprKind.Rational, ExprKind.SelfValue, ExprKind.Seq, ExprKind.SeqOf, ExprKind.Set, ExprKind.SetOf, ExprKind.Struct, ExprKind.Tuple, Item.Const, ModelEntry.Const, ModelEntry.Spec, PathStep.Field, PathStep.Index, PatternKind.BitVec, PatternKind.Int, Quant.All, Quant.Choose, Quant.Exists, Quant.Sum, RationalOp.Mul, Stmt.Let, Type.Tuple, TypeDef.Alias, TypeExprKind.Path, UseImports.Path, filtered-comprehension, flag.experimental-struct-lets, map.is_empty, map.len, map.update, method.map.all, method.map.any, method.map.filter, method.map.map_values, method.set.all, method.set.any, method.set.closure, method.set.count, method.set.domain, method.set.filter, method.set.flat_map, method.set.join, method.set.map, method.set.range, method.set.rclosure, method.set.reachable, method.set.transpose, model.extension, set.is_empty, set.len, setting.init, setting.invariants, setting.next, shorthand, spread

## Open requests by cause

Each request is one entry and model with one target. Counts overlap. Omissions describe additional open settings, so the rows cannot be summed.

| Cause or exclusion | Requests | Models | Also blocked by (shared requests) |
|---|---:|---|---|
| Omitted properties | 4 | `fair`, `missing`, `moving`, `unfair` | The checker selected no temporal certificate for the fairness request (2), Omitted fairness (3), The binder contains a step predicate (2) |
| Omitted fairness | 3 | `fair`, `missing`, `moving` | The checker selected no temporal certificate for the fairness request (1), Omitted properties (3), The binder contains a step predicate (2) |
| The binder contains a step predicate | 2 | `missing`, `moving` | Omitted fairness (2), Omitted properties (2) |
| The checker selected no temporal certificate for the fairness request | 2 | `fair`, `unfair` | Omitted fairness (1), Omitted properties (2) |
| Delivery proved and refuted as requested. Test-only expect@4 remains outside the negative claim | 1 | `scheduler_can_refuse` | None |
| The checker cannot certify a violation at an excluded successor | 1 | `beyond` | None |

## Inventory v2

All 599 extracted symbols mapped, 0 unclassified within the scan. 89 crosswalk entries are excluded (internal representations, test plumbing or grouping nodes). Every [catalog](../../ci/language_coverage/catalog.tsv) entry outside the measured pairs and exclusions is untested. Lowering-only forms and combinations remain a partial inventory. No language-wide percentage.

See the [method and exclusions](../../ci/language_coverage/README.md) and [compact evidence](../../ci/language_coverage/snapshot.json). The examples vary context with source declarations only. These checks give no credit for Pipeline, the fixed 294, blind or large instances, scale, every-size families or invariant discovery. The [fragment census](https://github.com/vrai-lang/vrai/issues/606) measures eligibility separately.

Boat collection took 1405.0 seconds after the Rust builds. Peak child RSS was 1246.1 MiB. The hosted job reports its own runner minutes. No forecast from this observation.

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

### Builtin.Max

**checked**. Set.max (`State::largest`). Both duties answered.

The maximum is n, which exceeds one at 2.

| Source | Rust default / experimental | Ordinary | f0 |
|---|---|---|---|
| [`largest_ok`](../../ci/language_coverage/sets.spock#L57) | yes / yes | ok | verified-full · induction [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |
| [`largest_bad`](../../ci/language_coverage/sets.spock#L62) | yes / yes | invariant | refuted · finite [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |

### Builtin.Min

**checked**. Set.min (`State::smallest`). Both duties answered.

The filter leaves n as the minimum. Only 2 exceeds one.

| Source | Rust default / experimental | Ordinary | f0 |
|---|---|---|---|
| [`smallest_ok`](../../ci/language_coverage/sets.spock#L64) | yes / yes | ok | verified-full · induction [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |
| [`smallest_bad`](../../ci/language_coverage/sets.spock#L69) | yes / yes | invariant | refuted · finite [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |

### Builtin.Subsets

**checked**. Set.subsets (`State::power_set`). Both duties answered.

The singleton and full set are subsets. The pair containing 2 is absent.

| Source | Rust default / experimental | Ordinary | f0 |
|---|---|---|---|
| [`power_set_ok`](../../ci/language_coverage/sets.spock#L71) | yes / yes | ok | verified-full · induction [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |
| [`power_set_bad`](../../ci/language_coverage/sets.spock#L76) | yes / yes | invariant | refuted · finite [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |

### Builtin.UnionAll

**checked**. Set.flatten (`State::flattened`). Both duties answered.

Flattening removes overlap at 0 and 1 but adds 2.

| Source | Rust default / experimental | Ordinary | f0 |
|---|---|---|---|
| [`flattened_ok`](../../ci/language_coverage/sets.spock#L78) | yes / yes | ok | verified-full · finite [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |
| [`flattened_bad`](../../ci/language_coverage/sets.spock#L83) | yes / yes | invariant | refuted · finite [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |

### set.is_empty

**checked**. Set.is_empty (`State::empty_set`). Both duties answered.

Only 2 survives the difference.

| Source | Rust default / experimental | Ordinary | f0 |
|---|---|---|---|
| [`empty_set_ok`](../../ci/language_coverage/sets.spock#L85) | yes / yes | ok | verified-full · finite [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |
| [`empty_set_bad`](../../ci/language_coverage/sets.spock#L90) | yes / yes | invariant | refuted · finite [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |

### set.len

**checked**. Set.len (`State::set_size`). Both duties answered.

Repeating either member preserves the size. Adding 2 raises it to three.

| Source | Rust default / experimental | Ordinary | f0 |
|---|---|---|---|
| [`set_size_ok`](../../ci/language_coverage/sets.spock#L92) | yes / yes | ok | verified-full · induction [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |
| [`set_size_bad`](../../ci/language_coverage/sets.spock#L97) | yes / yes | invariant | refuted · finite [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |

### method.set.all

**checked**. set.all (`State::every_member`). Both duties answered.

All members are below two until 2 joins the set.

| Source | Rust default / experimental | Ordinary | f0 |
|---|---|---|---|
| [`every_member_ok`](../../ci/language_coverage/sets.spock#L99) | yes / yes | ok | verified-full · induction [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |
| [`every_member_bad`](../../ci/language_coverage/sets.spock#L104) | yes / yes | invariant | refuted · finite [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |

### method.set.any

**checked**. set.any (`State::some_member`). Both duties answered.

A different member matches each toggle state. Neither matches 2.

| Source | Rust default / experimental | Ordinary | f0 |
|---|---|---|---|
| [`some_member_ok`](../../ci/language_coverage/sets.spock#L106) | yes / yes | ok | verified-full · induction [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |
| [`some_member_bad`](../../ci/language_coverage/sets.spock#L111) | yes / yes | invariant | refuted · finite [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |

### method.set.count

**checked**. set.count (`State::member_count`). Both duties answered.

The predicate counts one, two and then three members.

| Source | Rust default / experimental | Ordinary | f0 |
|---|---|---|---|
| [`member_count_ok`](../../ci/language_coverage/sets.spock#L113) | yes / yes | ok | verified-full · induction [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |
| [`member_count_bad`](../../ci/language_coverage/sets.spock#L118) | yes / yes | invariant | refuted · finite [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |

### method.set.filter

**checked**. set.filter (`State::kept_members`). Both duties answered.

The filter keeps 1 on both toggle states and also 2 after the jump.

| Source | Rust default / experimental | Ordinary | f0 |
|---|---|---|---|
| [`kept_members_ok`](../../ci/language_coverage/sets.spock#L120) | yes / yes | ok | verified-full · induction [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |
| [`kept_members_bad`](../../ci/language_coverage/sets.spock#L125) | yes / yes | invariant | refuted · finite [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |

### method.set.flat_map

**checked**. set.flat_map (`State::expanded`). Both duties answered.

The overlapping images stay within the bound until 2 contributes 3.

| Source | Rust default / experimental | Ordinary | f0 |
|---|---|---|---|
| [`expanded_ok`](../../ci/language_coverage/sets.spock#L127) | yes / yes | ok | verified-full · induction [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |
| [`expanded_bad`](../../ci/language_coverage/sets.spock#L132) | yes / yes | invariant | refuted · finite [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |

### method.set.map

**checked**. set.map (`State::images`). Both duties answered.

Shifting by 0 or 1 stays in bounds. Shifting by 2 produces 3.

| Source | Rust default / experimental | Ordinary | f0 |
|---|---|---|---|
| [`images_ok`](../../ci/language_coverage/sets.spock#L134) | yes / yes | ok | verified-full · induction [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |
| [`images_bad`](../../ci/language_coverage/sets.spock#L139) | yes / yes | invariant | refuted · finite [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |

### Builtin.HasKey

**checked**. Map.contains_key (`State::has_key`). Both duties answered.

Both toggle values are keys. The jump lands on a missing key.

| Source | Rust default / experimental | Ordinary | f0 |
|---|---|---|---|
| [`has_key_ok`](../../ci/language_coverage/maps.spock#L49) | yes / yes | ok | verified-full · induction [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |
| [`has_key_bad`](../../ci/language_coverage/maps.spock#L54) | yes / yes | invariant | refuted · finite [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |

### Builtin.Keys

**checked**. Map.keys (`State::key_set`). Both duties answered.

The keys include 3 and n. Only 2 falls outside the allowed set.

| Source | Rust default / experimental | Ordinary | f0 |
|---|---|---|---|
| [`key_set_ok`](../../ci/language_coverage/maps.spock#L56) | yes / yes | ok | verified-full · finite [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |
| [`key_set_bad`](../../ci/language_coverage/maps.spock#L61) | yes / yes | invariant | refuted · finite [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |

### Builtin.Remove

**checked**. Map.remove (`State::removed`). Both duties answered.

Removing either existing key leaves one entry. Removing 2 leaves both.

| Source | Rust default / experimental | Ordinary | f0 |
|---|---|---|---|
| [`removed_ok`](../../ci/language_coverage/maps.spock#L63) | yes / yes | ok | verified-full · induction [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |
| [`removed_bad`](../../ci/language_coverage/maps.spock#L68) | yes / yes | invariant | refuted · finite [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |

### map.is_empty

**checked**. Map.is_empty (`State::empty_map`). Both duties answered.

Removing both allowed keys leaves an entry only at 2.

| Source | Rust default / experimental | Ordinary | f0 |
|---|---|---|---|
| [`empty_map_ok`](../../ci/language_coverage/maps.spock#L70) | yes / yes | ok | verified-full · finite [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |
| [`empty_map_bad`](../../ci/language_coverage/maps.spock#L75) | yes / yes | invariant | refuted · finite [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |

### map.len

**checked**. Map.len (`State::map_size`). Both duties answered.

Replacing a value preserves two entries. Inserting key 2 adds a third.

| Source | Rust default / experimental | Ordinary | f0 |
|---|---|---|---|
| [`map_size_ok`](../../ci/language_coverage/maps.spock#L77) | yes / yes | ok | verified-full · induction [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |
| [`map_size_bad`](../../ci/language_coverage/maps.spock#L82) | yes / yes | invariant | refuted · finite [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |

### map.update

**checked**. Map.update (`State::replaced`). Both duties answered.

The overwritten value stays below two on the toggle and reaches 2 on the jump.

| Source | Rust default / experimental | Ordinary | f0 |
|---|---|---|---|
| [`replaced_ok`](../../ci/language_coverage/maps.spock#L84) | yes / yes | ok | verified-full · induction [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |
| [`replaced_bad`](../../ci/language_coverage/maps.spock#L89) | yes / yes | invariant | refuted · finite [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |

### method.map.all

**checked**. map.all (`State::every_entry`). Both duties answered.

Both values are bounded by their keys until key 1 holds 2.

| Source | Rust default / experimental | Ordinary | f0 |
|---|---|---|---|
| [`every_entry_ok`](../../ci/language_coverage/maps.spock#L91) | yes / yes | ok | verified-full · induction [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |
| [`every_entry_bad`](../../ci/language_coverage/maps.spock#L96) | yes / yes | invariant | refuted · finite [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |

### method.map.any

**checked**. map.any (`State::some_entry`). Both duties answered.

A matching entry exists for each toggle state but no entry has key 2.

| Source | Rust default / experimental | Ordinary | f0 |
|---|---|---|---|
| [`some_entry_ok`](../../ci/language_coverage/maps.spock#L98) | yes / yes | ok | verified-full · induction [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |
| [`some_entry_bad`](../../ci/language_coverage/maps.spock#L103) | yes / yes | invariant | refuted · finite [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |

### method.map.filter

**checked**. map.filter (`State::kept_entries`). Both duties answered.

Only key 0 survives until the value at key 1 rises to 2.

| Source | Rust default / experimental | Ordinary | f0 |
|---|---|---|---|
| [`kept_entries_ok`](../../ci/language_coverage/maps.spock#L105) | yes / yes | ok | verified-full · induction [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |
| [`kept_entries_bad`](../../ci/language_coverage/maps.spock#L110) | yes / yes | invariant | refuted · finite [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |

### method.map.map_values

**checked**. map.map_values (`State::shifted`). Both duties answered.

The shifted value at key 4 is 2 or 3 on the toggle and 4 after the jump.

| Source | Rust default / experimental | Ordinary | f0 |
|---|---|---|---|
| [`shifted_ok`](../../ci/language_coverage/maps.spock#L112) | yes / yes | ok | verified-full · induction [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |
| [`shifted_bad`](../../ci/language_coverage/maps.spock#L117) | yes / yes | invariant | refuted · finite [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |

### method.set.closure

**checked**. set.closure (`State::transitive`). Both duties answered.

A two-edge path connects 3 to 4 through either 0 or 1. Node 2 has no exit.

| Source | Rust default / experimental | Ordinary | f0 |
|---|---|---|---|
| [`transitive_ok`](../../ci/language_coverage/relations.spock#L37) | yes / yes | ok | verified-full · finite [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |
| [`transitive_bad`](../../ci/language_coverage/relations.spock#L42) | yes / yes | invariant | refuted · finite [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |

### method.set.domain

**checked**. set.domain (`State::sources`). Both duties answered.

Only the jump adds source 2.

| Source | Rust default / experimental | Ordinary | f0 |
|---|---|---|---|
| [`sources_ok`](../../ci/language_coverage/relations.spock#L44) | yes / yes | ok | verified-full · finite [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |
| [`sources_bad`](../../ci/language_coverage/relations.spock#L49) | yes / yes | invariant | refuted · finite [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |

### method.set.join

**checked**. set.join (`State::composed`). Both duties answered.

Either toggle value links the two relations. At 2 the join is empty.

| Source | Rust default / experimental | Ordinary | f0 |
|---|---|---|---|
| [`composed_ok`](../../ci/language_coverage/relations.spock#L51) | yes / yes | ok | verified-full · induction [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |
| [`composed_bad`](../../ci/language_coverage/relations.spock#L56) | yes / yes | invariant | refuted · finite [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |

### method.set.range

**checked**. set.range (`State::destinations`). Both duties answered.

The destinations stay in bounds until 2 appears.

| Source | Rust default / experimental | Ordinary | f0 |
|---|---|---|---|
| [`destinations_ok`](../../ci/language_coverage/relations.spock#L58) | yes / yes | ok | verified-full · finite [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |
| [`destinations_bad`](../../ci/language_coverage/relations.spock#L63) | yes / yes | invariant | refuted · finite [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |

### method.set.rclosure

**checked**. set.rclosure (`State::reflexive`). Both duties answered.

The declared nodes gain diagonal edges. Node 2 has none.

| Source | Rust default / experimental | Ordinary | f0 |
|---|---|---|---|
| [`reflexive_ok`](../../ci/language_coverage/relations.spock#L65) | yes / yes | ok | verified-full · induction [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |
| [`reflexive_bad`](../../ci/language_coverage/relations.spock#L70) | yes / yes | invariant | refuted · finite [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |

### method.set.reachable

**checked**. set.reachable (`State::connected`). Both duties answered.

Both 0 and 1 reach 4 via 3. Starting at 2 cannot reach 4.

| Source | Rust default / experimental | Ordinary | f0 |
|---|---|---|---|
| [`connected_ok`](../../ci/language_coverage/relations.spock#L72) | yes / yes | ok | verified-full · finite [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |
| [`connected_bad`](../../ci/language_coverage/relations.spock#L77) | yes / yes | invariant | refuted · finite [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |

### method.set.transpose

**checked**. set.transpose (`State::reversed`). Both duties answered.

The reversed edges connect 4 to both toggle values but never to 2.

| Source | Rust default / experimental | Ordinary | f0 |
|---|---|---|---|
| [`reversed_ok`](../../ci/language_coverage/relations.spock#L79) | yes / yes | ok | verified-full · induction [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |
| [`reversed_bad`](../../ci/language_coverage/relations.spock#L84) | yes / yes | invariant | refuted · finite [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |

### setting.init

**checked**. init (`State::initial_bound`). Both duties answered.

Reflection fixes the initial 1. Starting at 0 instead reaches 2 on the first step.

| Source | Rust default / experimental | Ordinary | f0 |
|---|---|---|---|
| [`initial_bound_ok`](../../ci/language_coverage/settings.spock#L22) | yes / yes | ok | verified-full · induction [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |
| [`initial_bound_bad`](../../ci/language_coverage/settings.spock#L27) | yes / yes | invariant | refuted · finite [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |

### setting.next

**checked**. next (`State::unit_interval`). Both duties answered.

From 0 the toggle stays in the unit interval. The jump reaches 2.

| Source | Rust default / experimental | Ordinary | f0 |
|---|---|---|---|
| [`unit_interval_ok`](../../ci/language_coverage/settings.spock#L29) | yes / yes | ok | verified-full · induction [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |
| [`unit_interval_bad`](../../ci/language_coverage/settings.spock#L34) | yes / yes | invariant | refuted · finite [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |

### setting.invariants

**checked**. invariants (`State::avoids_two`). Both duties answered.

Stuttering at 0 satisfies the invariant. Jumping to 2 breaks it.

| Source | Rust default / experimental | Ordinary | f0 |
|---|---|---|---|
| [`avoids_two_ok`](../../ci/language_coverage/settings.spock#L36) | yes / yes | ok | verified-full · induction [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |
| [`avoids_two_bad`](../../ci/language_coverage/settings.spock#L41) | yes / yes | invariant | refuted · finite [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |

### model.extension

**checked**. model.extension (`State::near_start`). Both duties answered.

The child replaces the failing step with a toggle. The grandchild restores it and breaks the inherited bound.

| Source | Rust default / experimental | Ordinary | f0 |
|---|---|---|---|
| [`near_start_ok`](../../ci/language_coverage/settings.spock#L49) | yes / yes | ok | verified-full · induction [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |
| [`near_start_bad`](../../ci/language_coverage/settings.spock#L50) | yes / yes | invariant | refuted · finite [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |

### ModelEntry.Spec

**checked**. ModelEntry / Spec (`State::stays_small`). Both duties answered.

Both specs start at 0. Only the second spec supplies a step to 2.

| Source | Rust default / experimental | Ordinary | f0 |
|---|---|---|---|
| [`stays_small_ok`](../../ci/language_coverage/settings.spock#L54) | yes / yes | ok | verified-full · induction [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |
| [`stays_small_bad`](../../ci/language_coverage/settings.spock#L59) | yes / yes | invariant | refuted · finite [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |

### ModelEntry.Const

**checked**. ModelEntry / Const (`State::narrow`). Both duties answered.

The first step subtracts 0 from WIDTH. A binding of 1 satisfies the bound and 2 breaks it.

| Source | Rust default / experimental | Ordinary | f0 |
|---|---|---|---|
| [`narrow_ok`](../../ci/language_coverage/bindings.spock#L10) | yes / yes | ok | verified-full · induction [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |
| [`narrow_bad`](../../ci/language_coverage/bindings.spock#L16) | yes / yes | invariant | refuted · finite [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |

### Domain.In

**checked**. Domain / In (`State::member`). Both duties answered.

The set contains witnesses for 0 and 1 but none for 2.

| Source | Rust default / experimental | Ordinary | f0 |
|---|---|---|---|
| [`member_ok`](../../ci/language_coverage/quantified_domains.spock#L19) | yes / yes | ok | verified-full · induction [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |
| [`member_bad`](../../ci/language_coverage/quantified_domains.spock#L24) | yes / yes | invariant | refuted · finite [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |

### Domain.Seq

**checked**. Domain / Seq (`State::repeated`). Both duties answered.

Counting both occurrences gives 0 or 2 on the toggle and 4 on the jump.

| Source | Rust default / experimental | Ordinary | f0 |
|---|---|---|---|
| [`repeated_ok`](../../ci/language_coverage/quantified_domains.spock#L26) | yes / yes | ok | verified-full · induction [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |
| [`repeated_bad`](../../ci/language_coverage/quantified_domains.spock#L31) | yes / yes | invariant | refuted · finite [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |

### Domain.Type

**checked**. Domain / Type (`State::typed`). Both duties answered.

Both Boolean values are needed to cover the toggle. Neither gives 2.

| Source | Rust default / experimental | Ordinary | f0 |
|---|---|---|---|
| [`typed_ok`](../../ci/language_coverage/quantified_domains.spock#L33) | yes / yes | ok | verified-full · induction [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |
| [`typed_bad`](../../ci/language_coverage/quantified_domains.spock#L38) | yes / yes | invariant | refuted · finite [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |

### Quant.All

**checked**. Quant / All (`State::universal`). Both duties answered.

Both pairs sum to 1. At 2 the universal bound fails.

| Source | Rust default / experimental | Ordinary | f0 |
|---|---|---|---|
| [`universal_ok`](../../ci/language_coverage/quantified_domains.spock#L40) | yes / yes | ok | verified-full · induction [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |
| [`universal_bad`](../../ci/language_coverage/quantified_domains.spock#L45) | yes / yes | invariant | refuted · finite [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |

### Quant.Exists

**checked**. Quant / Exists (`State::witness`). Both duties answered.

A different tuple witnesses each toggle state. No tuple starts with 2.

| Source | Rust default / experimental | Ordinary | f0 |
|---|---|---|---|
| [`witness_ok`](../../ci/language_coverage/quantified_domains.spock#L47) | yes / yes | ok | verified-full · induction [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |
| [`witness_bad`](../../ci/language_coverage/quantified_domains.spock#L52) | yes / yes | invariant | refuted · finite [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |

### Quant.Choose

**checked**. Quant / Choose (`State::chosen`). Both duties answered.

Each state has one choice. Only the choice at 2 breaks the bound.

| Source | Rust default / experimental | Ordinary | f0 |
|---|---|---|---|
| [`chosen_ok`](../../ci/language_coverage/quantified_domains.spock#L54) | yes / yes | ok | verified-full · induction [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |
| [`chosen_bad`](../../ci/language_coverage/quantified_domains.spock#L59) | yes / yes | invariant | refuted · finite [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |

### Quant.Sum

**checked**. Quant / Sum (`State::total`). Both duties answered.

The sum is 0 or 3 on the toggle and 6 after the jump.

| Source | Rust default / experimental | Ordinary | f0 |
|---|---|---|---|
| [`total_ok`](../../ci/language_coverage/quantified_domains.spock#L61) | yes / yes | ok | verified-full · induction [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |
| [`total_bad`](../../ci/language_coverage/quantified_domains.spock#L66) | yes / yes | invariant | refuted · finite [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |

### ExprKind.Index

**checked**. ExprKind / Index (`State::indexed`). Both duties answered.

Only index 2 selects false. All three indices are in bounds.

| Source | Rust default / experimental | Ordinary | f0 |
|---|---|---|---|
| [`indexed_ok`](../../ci/language_coverage/collections.spock#L17) | yes / yes | ok | verified-full · induction [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |
| [`indexed_bad`](../../ci/language_coverage/collections.spock#L22) | yes / yes | invariant | refuted · finite [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |

### ExprKind.Seq

**checked**. ExprKind / Seq (`State::ordered`). Both duties answered.

Only the jump produces the forbidden ordered pair.

| Source | Rust default / experimental | Ordinary | f0 |
|---|---|---|---|
| [`ordered_ok`](../../ci/language_coverage/collections.spock#L24) | yes / yes | ok | verified-full · induction [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |
| [`ordered_bad`](../../ci/language_coverage/collections.spock#L29) | yes / yes | invariant | refuted · finite [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |

### ExprKind.Set

**checked**. ExprKind / Set (`State::dedup`). Both duties answered.

Inserting 0 or 1 leaves the set unchanged. Inserting 2 adds an element.

| Source | Rust default / experimental | Ordinary | f0 |
|---|---|---|---|
| [`dedup_ok`](../../ci/language_coverage/collections.spock#L31) | yes / yes | ok | verified-full · induction [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |
| [`dedup_bad`](../../ci/language_coverage/collections.spock#L36) | yes / yes | invariant | refuted · finite [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |

### ExprKind.Map

**checked**. ExprKind / Map (`State::table`). Both duties answered.

The map swaps 0 and 1 but fixes 2.

| Source | Rust default / experimental | Ordinary | f0 |
|---|---|---|---|
| [`table_ok`](../../ci/language_coverage/collections.spock#L38) | yes / yes | ok | verified-full · induction [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |
| [`table_bad`](../../ci/language_coverage/collections.spock#L43) | yes / yes | invariant | refuted · finite [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |

### ExprKind.SeqOf

**checked**. ExprKind / SeqOf (`State::sequence`). Both duties answered.

The last repeated element maps to 1 or 2 on the toggle and 3 after the jump.

| Source | Rust default / experimental | Ordinary | f0 |
|---|---|---|---|
| [`sequence_ok`](../../ci/language_coverage/collections.spock#L45) | yes / yes | ok | verified-full · induction [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |
| [`sequence_bad`](../../ci/language_coverage/collections.spock#L50) | yes / yes | invariant | refuted · finite [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |

### ExprKind.SetOf

**checked**. ExprKind / SetOf (`State::image`). Both duties answered.

The tuple sums include 0 and 1 but exclude 2.

| Source | Rust default / experimental | Ordinary | f0 |
|---|---|---|---|
| [`image_ok`](../../ci/language_coverage/collections.spock#L52) | yes / yes | ok | verified-full · induction [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |
| [`image_bad`](../../ci/language_coverage/collections.spock#L57) | yes / yes | invariant | refuted · finite [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |

### filtered-comprehension

**checked**. filtered comprehension (`State::filtered`). Both duties answered.

Filtering leaves two elements at 0, one at 1 and none at 2.

| Source | Rust default / experimental | Ordinary | f0 |
|---|---|---|---|
| [`filtered_ok`](../../ci/language_coverage/collections.spock#L59) | yes / yes | ok | verified-full · induction [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |
| [`filtered_bad`](../../ci/language_coverage/collections.spock#L64) | yes / yes | invariant | refuted · finite [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |

### PathStep.Index

**checked**. PathStep / Index (`State::updated`). Both duties answered.

The indexed update clears slot 2 only on the jump.

| Source | Rust default / experimental | Ordinary | f0 |
|---|---|---|---|
| [`updated_ok`](../../ci/language_coverage/collections.spock#L66) | yes / yes | ok | verified-full · finite [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |
| [`updated_bad`](../../ci/language_coverage/collections.spock#L71) | yes / yes | invariant | refuted · finite [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |

### ExprKind.SelfValue

**checked**. ExprKind / SelfValue (`State::receiver`). Both duties answered.

The whole receiver equals the forbidden state only at 2.

| Source | Rust default / experimental | Ordinary | f0 |
|---|---|---|---|
| [`receiver_ok`](../../ci/language_coverage/records.spock#L28) | yes / yes | ok | verified-full · induction [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |
| [`receiver_bad`](../../ci/language_coverage/records.spock#L33) | yes / yes | invariant | refuted · finite [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |

### ExprKind.Field

**checked**. ExprKind / Field (`State::selected`). Both duties answered.

The right field exceeds the left only at 2.

| Source | Rust default / experimental | Ordinary | f0 |
|---|---|---|---|
| [`selected_ok`](../../ci/language_coverage/records.spock#L35) | yes / yes | ok | verified-full · induction [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |
| [`selected_bad`](../../ci/language_coverage/records.spock#L40) | yes / yes | invariant | refuted · finite [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |

### ExprKind.Struct

**checked**. ExprKind / Struct (`State::built`). Both duties answered.

Only the record built at 2 equals the forbidden record.

| Source | Rust default / experimental | Ordinary | f0 |
|---|---|---|---|
| [`built_ok`](../../ci/language_coverage/records.spock#L42) | yes / yes | ok | verified-full · induction [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |
| [`built_bad`](../../ci/language_coverage/records.spock#L47) | yes / yes | invariant | refuted · finite [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |

### ExprKind.Tuple

**checked**. ExprKind / Tuple (`State::tupled`). Both duties answered.

The first tuple component reaches 2 only on the jump.

| Source | Rust default / experimental | Ordinary | f0 |
|---|---|---|---|
| [`tupled_ok`](../../ci/language_coverage/records.spock#L49) | yes / yes | ok | verified-full · induction [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |
| [`tupled_bad`](../../ci/language_coverage/records.spock#L54) | yes / yes | invariant | refuted · finite [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |

### ExprKind.Component

**checked**. ExprKind / Component (`State::component`). Both duties answered.

Reading component 1 gives 0 or 1 on the toggle and 2 on the jump.

| Source | Rust default / experimental | Ordinary | f0 |
|---|---|---|---|
| [`component_ok`](../../ci/language_coverage/records.spock#L56) | yes / yes | ok | verified-full · induction [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |
| [`component_bad`](../../ci/language_coverage/records.spock#L61) | yes / yes | invariant | refuted · finite [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |

### shorthand

**checked**. shorthand (`State::shortened`). Both duties answered.

The shorthand field reads the local value, which is negative only at 2.

| Source | Rust default / experimental | Ordinary | f0 |
|---|---|---|---|
| [`shortened_ok`](../../ci/language_coverage/records.spock#L63) | yes / yes | ok | verified-full · induction [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |
| [`shortened_bad`](../../ci/language_coverage/records.spock#L68) | yes / yes | invariant | refuted · finite [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |

### spread

**checked**. Record update with spread (`State::preserved`). Both duties answered.

The spread preserves the left field. Only 2 exceeds the new right field.

| Source | Rust default / experimental | Ordinary | f0 |
|---|---|---|---|
| [`preserved_ok`](../../ci/language_coverage/records.spock#L70) | yes / yes | ok | verified-full · induction [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |
| [`preserved_bad`](../../ci/language_coverage/records.spock#L75) | yes / yes | invariant | refuted · finite [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |

### PathStep.Field

**checked**. PathStep / Field (`State::replaced`). Both duties answered.

Updating the left field breaks the ordering only at 2.

| Source | Rust default / experimental | Ordinary | f0 |
|---|---|---|---|
| [`replaced_ok`](../../ci/language_coverage/records.spock#L77) | yes / yes | ok | verified-full · induction [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |
| [`replaced_bad`](../../ci/language_coverage/records.spock#L82) | yes / yes | invariant | refuted · finite [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |

### Item.Const

**checked**. Item / Const (`State::permitted`). Both duties answered.

The declared ceiling accepts both 0 and 1 but rejects 2.

| Source | Rust default / experimental | Ordinary | f0 |
|---|---|---|---|
| [`permitted_ok`](../../ci/language_coverage/values.spock#L21) | yes / yes | ok | verified-full · induction [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |
| [`permitted_bad`](../../ci/language_coverage/values.spock#L26) | yes / yes | invariant | refuted · finite [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |

### ExprKind.If

**checked**. ExprKind / If (`State::branch`). Both duties answered.

The toggle uses both arms. At 2 the nonzero arm fails.

| Source | Rust default / experimental | Ordinary | f0 |
|---|---|---|---|
| [`branch_ok`](../../ci/language_coverage/values.spock#L28) | yes / yes | ok | verified-full · induction [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |
| [`branch_bad`](../../ci/language_coverage/values.spock#L33) | yes / yes | invariant | refuted · finite [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |

### BinaryOp.Mul

**checked**. BinaryOp / Mul (`State::square`). Both duties answered.

Squaring 0 and 1 preserves them. Squaring 2 gives 4.

| Source | Rust default / experimental | Ordinary | f0 |
|---|---|---|---|
| [`square_ok`](../../ci/language_coverage/values.spock#L35) | yes / yes | ok | verified-full · finite [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |
| [`square_bad`](../../ci/language_coverage/values.spock#L40) | yes / yes | invariant | refuted · finite [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |

### BinaryOp.Div

**checked**. BinaryOp / Div (`State::half`). Both duties answered.

Integer halves of 0 and 1 are zero. The half of 2 is one.

| Source | Rust default / experimental | Ordinary | f0 |
|---|---|---|---|
| [`half_ok`](../../ci/language_coverage/values.spock#L42) | yes / yes | ok | verified-full · induction [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |
| [`half_bad`](../../ci/language_coverage/values.spock#L47) | yes / yes | invariant | refuted · finite [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |

### BinaryOp.Rem

**checked**. BinaryOp / Rem (`State::residue`). Both duties answered.

0 and 1 equal their residues modulo two. 2 has residue zero.

| Source | Rust default / experimental | Ordinary | f0 |
|---|---|---|---|
| [`residue_ok`](../../ci/language_coverage/values.spock#L49) | yes / yes | ok | verified-full · induction [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |
| [`residue_bad`](../../ci/language_coverage/values.spock#L54) | yes / yes | invariant | refuted · finite [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |

### ExprKind.BitVec

**checked**. ExprKind / BitVec (`State::offset`). Both duties answered.

Adding the signed minimum to 0 and 1 gives at most -127. At 2 the sum is -126.

| Source | Rust default / experimental | Ordinary | f0 |
|---|---|---|---|
| [`offset_ok`](../../ci/language_coverage/fixed.spock#L18) | yes / yes | ok | verified-full · induction [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |
| [`offset_bad`](../../ci/language_coverage/fixed.spock#L23) | yes / yes | invariant | refuted · finite [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |

### PatternKind.BitVec

**checked**. PatternKind / BitVec (`State::endpoints`). Both duties answered.

The signed patterns match -128 and -127. At 2 the value -126 falls through.

| Source | Rust default / experimental | Ordinary | f0 |
|---|---|---|---|
| [`endpoints_ok`](../../ci/language_coverage/fixed.spock#L25) | yes / yes | ok | verified-full · induction [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |
| [`endpoints_bad`](../../ci/language_coverage/fixed.spock#L30) | yes / yes | invariant | refuted · finite [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |

### PatternKind.Int

**checked**. PatternKind / Int (`State::matched`). Both duties answered.

0 and 1 match distinct integer arms. 2 falls through.

| Source | Rust default / experimental | Ordinary | f0 |
|---|---|---|---|
| [`matched_ok`](../../ci/language_coverage/values.spock#L56) | yes / yes | ok | verified-full · induction [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |
| [`matched_bad`](../../ci/language_coverage/values.spock#L61) | yes / yes | invariant | refuted · finite [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |

### Stmt.Let

**checked**. Stmt / Let (`State::single`). Both duties answered.

An action binds Pending<Int> to Some(1) or None to alternate 0 and 1. Binding Some(2) breaks the bound.

| Source | Rust default / experimental | Ordinary | f0 |
|---|---|---|---|
| [`single_ok`](../../ci/language_coverage/alias_action.spock#L21) | yes / yes | ok | verified-full · induction [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |
| [`single_bad`](../../ci/language_coverage/alias_action.spock#L26) | yes / yes | invariant | refuted · finite [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |

### TypeDef.Alias

**checked**. TypeDef / Alias (`State::reversed`). Both duties answered.

Reversed<Int, Bool> puts the counter second. The bound accepts 0 and 1 and fails at 2.

| Source | Rust default / experimental | Ordinary | f0 |
|---|---|---|---|
| [`reversed_ok`](../../ci/language_coverage/aliases.spock#L23) | yes / yes | ok | verified-full · induction [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |
| [`reversed_bad`](../../ci/language_coverage/aliases.spock#L28) | yes / yes | invariant | refuted · finite [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |

### TypeExprKind.Path

**checked**. TypeExprKind / Path (`State::tagged`). Both duties answered.

Tagged resolves through Reversed at Int and Bool. The Boolean tag records equality to 1 and fails at 2.

| Source | Rust default / experimental | Ordinary | f0 |
|---|---|---|---|
| [`tagged_ok`](../../ci/language_coverage/aliases.spock#L30) | yes / yes | ok | verified-full · induction [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |
| [`tagged_bad`](../../ci/language_coverage/aliases.spock#L35) | yes / yes | invariant | refuted · finite [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |

### Type.Tuple

**checked**. Type / Tuple (`State::paired`). Both duties answered.

Destructuring (n, 1) orders the fields at 0 and 1 but reverses them at 2.

| Source | Rust default / experimental | Ordinary | f0 |
|---|---|---|---|
| [`paired_ok`](../../ci/language_coverage/values.spock#L63) | yes / yes | ok | verified-full · induction [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |
| [`paired_bad`](../../ci/language_coverage/values.spock#L68) | yes / yes | invariant | refuted · finite [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |

### ExprKind.Rational

**checked**. ExprKind / Rational (`State::discounted`). Both duties answered.

Adding -0.5 to 0 and 1 gives at most one half. At 2 the sum is three halves.

| Source | Rust default / experimental | Ordinary | f0 |
|---|---|---|---|
| [`discounted_ok`](../../ci/language_coverage/decimal.spock#L19) | yes / yes | ok | verified-full · finite [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |
| [`discounted_bad`](../../ci/language_coverage/decimal.spock#L24) | yes / yes | invariant | refuted · finite [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |

### RationalOp.Mul

**checked**. RationalOp / Mul (`State::scaled`). Both duties answered.

The rate 1.25e-1 is exactly one eighth. Multiplying by 2 exceeds the bound.

| Source | Rust default / experimental | Ordinary | f0 |
|---|---|---|---|
| [`scaled_ok`](../../ci/language_coverage/decimal.spock#L26) | yes / yes | ok | verified-full · finite [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |
| [`scaled_bad`](../../ci/language_coverage/decimal.spock#L31) | yes / yes | invariant | refuted · finite [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |

### ArithMode.Wrapping

**checked**. ArithMode / Wrapping (`State::wraps`). Both duties answered.

254 plus two wraps to zero. From 253 the same addition yields 255.

| Source | Rust default / experimental | Ordinary | f0 |
|---|---|---|---|
| [`wraps_ok`](../../ci/language_coverage/byte.spock#L9) | yes / yes | ok | verified-full · induction [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |
| [`wraps_bad`](../../ci/language_coverage/byte.spock#L14) | yes / yes | invariant | refuted · finite [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |

### UseImports.Path

**checked**. UseImports / Path (`State::below`). Both duties answered.

The qualified imported bound accepts 0 and 1 but rejects 2.

| Source | Rust default / experimental | Ordinary | f0 |
|---|---|---|---|
| [`below_ok`](../../ci/language_coverage/imported.spock#L11) | yes / yes | ok | verified-full · induction [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |
| [`below_bad`](../../ci/language_coverage/imported.spock#L16) | yes / yes | invariant | refuted · finite [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |

### flag.experimental-struct-lets

**checked**. experimental-struct-lets (`State::extracted`). Both duties answered.

A struct let reads the reachable field at 0, 1 and the failing 2.

| Source | Rust default / experimental | Ordinary | f0 |
|---|---|---|---|
| [`extracted_ok`](../../ci/language_coverage/destructure.spock#L10) | no / yes | ok | verified-full · induction [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |
| [`extracted_bad`](../../ci/language_coverage/destructure.spock#L15) | no / yes | invariant | refuted · finite [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |

### fair.visits

**checked**. Quantified visits under weak fairness (`State::visits`). Both duties answered.

Weak fairness forces visits to 0 and 1. The jump cycle visits only 0 and 2.

| Source | Rust default / experimental | Ordinary | f0 |
|---|---|---|---|
| [`visits_ok`](../../ci/language_coverage/visits.spock#L17) | yes / yes | ok | verified-full · finite [`BehaviorStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/BehaviorStatementV11.lean) |
| [`visits_bad`](../../ci/language_coverage/visits.spock#L23) | yes / yes | property | refuted · finite [`BehaviorStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/BehaviorStatementV11.lean) |

### constrained.fair.visits

**checked**. Quantified visits with constrained successors and weak fairness (`State::bounded`). Both duties answered.

The constraint excludes the jump to 2. The admitted toggle visits 1. The broken cycle alternates between 0 and -1.

| Source | Rust default / experimental | Ordinary | f0 |
|---|---|---|---|
| [`bounded_ok`](../../ci/language_coverage/visits.spock#L29) | yes / yes | ok | verified-full-constrained · finite [`ConfinedStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/ConfinedStatementV11.lean) · under `constraints@2` |
| [`bounded_bad`](../../ci/language_coverage/visits.spock#L36) | yes / yes | property | refuted · finite [`ConfinedStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/ConfinedStatementV11.lean) · under `constraints@2` |
