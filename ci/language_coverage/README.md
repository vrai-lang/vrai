# Language coverage

[Report](../../docs/research/language-coverage.md) · [F0019](../../docs/F0019-surface-semantics.md) · [F0030](../../docs/F0030-proof-direction.md)

Run the recipes here. `just check` needs Python 3.11+ and the checkout only.
It verifies the inventory, negative controls, unsigned observations and byte-for-byte
report regeneration. The pull request workflow runs this check. `just report`
writes the Markdown offline.

## Inventory

[Catalog](catalog.tsv) columns are area, stable ID, context and space-separated
source symbols. A dash is an explicit manual context. One symbol has one home.
An AST node and its IR counterpart can share a row. Different operator domains,
binder contexts and receiver types are separate. Changing syntax alone (such
as pipe versus fn closure spelling) adds no coverage. A pair exercises only its
ID, never all constituents. Every row without a pair remains pending, even
when older readers refused it.

The scan covers public enums in [ast.rs](../../spock/crates/spock_syntax/src/ast.rs)
and [spock_ir](../../spock/crates/spock_ir/src), the IR Model fields, the SETTINGS table and typed method arms in
[lower.rs](../../spock/crates/spock_types/src/lower.rs), the type checker's
experimental features and the receiver-specific method arms in
[hofs.rs](../../spock/crates/spock_types/src/lower/hofs.rs).
This is a scanner for these declarations, not a Rust parser. The source lock
also catches new files, macros, changed formatting, imports, overloads and
lowering paths outside the scanner. Review each difference from `just sources`,
reconcile the crosswalk, then update the lock. Record the catalog SHA-256 and
reason in [version.txt](version.txt), newest first, listing additions, mergers
and retirements. Never reuse an ID with a different meaning.

Excluded rows document internal value representations, errors, storage and
analysis helpers, ranking verification conditions, trace roles, test data,
the internal Defined wrapper and umbrella tags whose children have their
own rows. Driver and aggregate feature switches are build plumbing. The
test-only expect setting is split by form. Private drop stacks, parser tokens,
file errors and lowering implementation enums are outside the language scan.
Formatter-only modules, dedicated tests.rs files and tests_check.rs are outside the fingerprint. Inline test edits can still change a production file fingerprint.

## Experimental expectation controls

The [live grade controls](grades.py) run through `just grades` in the
[experimental CLI](../../formal/experimental/f0/frontend/cli/). They check
matches and mismatches independently of the fixture suffix and raw exit.
The six existing expectation rows keep their denominator. Five have
experimental grade controls, and `expect.empty_init` remains open.
Track the seventh form, `expect.assumption`, separately. The stateless
controls distinguish false from fault. Stateful grading remains open.
The frozen collector requests raw evidence only. `chance.retry` stays
partial while its expectation is unchecked. Grade mismatches add zero
model refutations. These controls change no coverage totals.

## Choosing examples

The [December study](../../docs/research/2026-12-25-language-gaps.md) supplies
leads, including absent library methods and flagged features. Its 264 probes
and 155 requests supply no results here. We split grouped features in
[scope_counts](../../docs/research/scope_counts.py), including Mul, Div and Rem.
The [operator trees](../temporal_inventory.py) in the [request inventory](../temporal_inventory.txt)
show Always(Possibly(State)) in recovery_routes, AlmostSurely in retry_delivery,
and All with recurrent Step in allocator_implementation refinement fairness.
Co-occurrence selects tests only. The quantified toggle adapts the moving
case in [bound_properties](../../formal/experimental/f0/frontend/cli/exercises/bound_properties.py).
The stranded route preserves the same property while removing one state's exit.
The same delivery duty is requested in both unmodified retry models.

## Probing the 54 untested IDs

The [hosted run](https://github.com/vrai-lang/vrai/actions/runs/52253868003)
had 401 pairs for 455 IDs. At `0e55573ba6` we tried both sides of the
remaining 54 using the [first](../language_pairs/first),
[middle](../language_pairs/middle) and [last](../language_pairs/last)
diagnostics. The probe used debug builds with the matrix features, both
lowering profiles, ordinary Spock and the experimental source checker.
These observations are diagnostic. They leave the locked report unchanged.

Twenty pairs met the live checks. Each positive verified in its requested
scope and each negative refuted the named duty with an audited result.
The [registry](expansion.py) gives the witnesses and pins the files.

- `ExprKind.Int`, `ExprKind.Atom`, `ModelEntry.Atoms` and `ModelEntry.Type`
  exercise a numeric boundary, literal bindings, domain size and handler choice.
- `Item.Interface`, `TraitKeyword.Effect`, `TraitKeyword.Trait`, `effect-handler`
  and `pure-trait-law` exercise dispatch or a generated law. The law runs
  `law_ok_laws` and `law_bad_laws`. The written models alone only ask for an assumption.
- `function-constant`, `function-parameter`, `local-function`, `method.seq.all`,
  `method.seq.any`, `method.seq.fold` and `method.seq.map` exercise functions
  as values. The four methods use inline callbacks.
- `branch.deadline`, `constrained.property`, `refinement.constraint` and
  `setting.symmetry` exercise a missed deadline, a stuttering counterexample,
  an unmatched admitted step and a second occupied seat in a distinct orbit.
  The latter two require a final proof beyond the initial safety projection.

### Generic data

Three more pairs use the same invariant and receipt checks as the literal
cases. Each reads the reachable integer through a different declaration,
a [record](../language_pairs/first/generic_record.spock), an
[inherent method](../language_pairs/first/generic_method.spock) or a
[variant](../language_pairs/first/generic_sum.spock). The toggle keeps the
integer below 2. The jump reaches 2 on its first step. These registrations
leave the locked report unchanged.

### Two-state safety

[`Temporal.Step`](../language_pairs/last/two_state.spock) uses the behavior
claim for the written `properties` occurrence. The ordinary step failure
and the refuting lasso must both show the jump from 0 to 2.

### Fair reachability

[`BranchOp.PossiblyFair` and `bounded.possibly_fair`](../language_pairs/last/continuation.spock)
both reach 1 in one change. Only the advancing model can continue fairly.
The matrix requires an audited `FairReachStatementV11.Claim` for the written
bound, weak exit and property. Parking must refute that property from the
single start at 0 without a lasso. These registrations leave the locked
report unchanged until a fresh measurement.

### Remaining gaps

These remaining IDs stay in the catalog. The blockers below refer to the tested
forms. A refusal or a successful check of a different duty supplies no pair.

| IDs | What blocked the pair |
|---|---|
| `ExprKind.GenericPath`, `flag.experimental-generic-functions`, `flag.experimental-ghost-carriers` | Both sides give the expected answers with features enabled. Default lowering refuses generic functions or ghost fields. |
| `PathStep.Component`, `ExprKind.Hole` | The tuple models verify and refute a field read. The component path and wildcard occur in trace observations, which the source checker never receives. A standalone `_` is invalid as a value. |
| `TypeDefKind.Abstract`, `Pattern.Atom`, `if-without-else` | Finite lowering requires atoms for `Seat`, rejects `Color::red` as a constructor and requires an else branch for a Boolean value. |
| `flag.experimental-action-guards`, `flag.experimental-predicate-patterns` | Both lowering profiles reject guarded action matches and predicate patterns. |
| `CarrierPath.Field`, `CarrierPath.Keyed`, `setting.covers` | Default lowering rejects ghost fields. With those enabled, the check command refuses covers goals. |
| `deadline.fair`, `past.fair` | The engine refuses branching deadlines with model fairness and cannot restrict past prefixes to fair extensions. |
| `symmetry.property`, `setting.view` | The engine refuses liveness under symmetry and views on the full state graph. |
| `expect.deadlock`, `expect.empty_init`, `expect.invariant`, `expect.ok`, `expect.property`, `expect.step_property` | The receipts omit the expectation grade. The empty-initial-state negative also stops without a generated state. |
| `setting.assumptions` | The stateful positive verifies. At `N = 0` ordinary Spock reports the false assumption, but loading stops before a checked refutation. |
| `setting.inputs`, `setting.environment`, `setting.log`, `setting.rankings` | The underlying invariant or temporal result omits the setting being tested. |

## Refresh

**Language coverage** runs the offline check on pull requests and merge groups.
The source lock, catalog and version describe the checkout. Updating them
alone selects no pairs. Regenerate the report when the catalog changes.
Only the locked historical run may retain earlier inventory hashes. New
measurements must match the checkout, and the report still requires every
exercised ID to be present and non-excluded.

Selection runs independently of the snapshot check. A changed fixture
blocks merging stale evidence but can still produce a fresh artifact.
Manual dispatch checks the live inventory and collects all pairs without
requiring a replacement snapshot in advance.

The [live registry](expansion.py) extends the [registrations from the locked
run](measured.py). The latter file is the original expansion.py, byte for byte.
Only that historical run can use the earlier hash and pair set. A live full run
requires the union. Adding a candidate leaves the historical report unchanged.

Some pairs borrow fixtures from the [diagnostic suites](../language_pairs).
The new registrations bind the source and its imports by hash so that an edit
requires reviewing the reachable examples again. The [candidate checks](candidate_checks.py)
compare the ordinary outcome and path with the requested duty, then check
the statement, occurrence, scope, witness and final audit. They use the
[middle suite receipt checks](../language_pairs/middle/receipt_checks.py)
for compositions, ordinary refinement and two-state declaration checks.
The fair refinement counterexample uses the diagnostic clause check.
Stateless assumptions have no state trace or engine.

The hosted job tests swapped receipts and changed verdicts on the same
observations before writing its summary. Run `just -f hosted.just controls`
to repeat those tests against raw.json without invoking either checker.
A successful diagnostic pair does not update the snapshot or grant credit.

Fixture edits select pairs by entry and imported files.
Shared harness edits affect every pair. A changed implementation outside this
directory only gets the fast inventory and controls. Both dump profiles
must agree on the entire file list, including the second import in the chain
from `indirect` through `bridge` to `limits`. The shared limit also supplies
the individual, wildcard, list and renamed imports.

The owner runs the complete matrix on demand with **Run workflow** on
[Language coverage](../../.github/workflows/language-coverage.yml). There is
no scheduled run. The two recipes in [hosted.just](hosted.just) select rows
and run them on a single hosted runner. The job uses the verified f0 Lean,
spock and default dumper caches, builds the flagged dumper and reuses the
CLI's sealed compiled library in the same home across all cases. Runner minutes
round up elapsed time in the measurement job from the first step through
validation, excluding queue, inventory, upload and log scanning. Collection
seconds exclude the Rust builds. Peak child RSS is the largest child process
high-water mark in KiB, not aggregate memory.

The artifact contains raw.json and, after successful validation, summary.json.
Only a complete run at the intended commit is a snapshot candidate. A subset
cannot be promoted. Empty runs, malformed evidence and disagreements fail.
A loss against the reviewed reference fails the job and is named in the
summary. The initial reference is the provisional pilot, whose measurement
revision has no recorded clearance here. Its comparison is diagnostic only.

One owner updates snapshots manually by PR. Check the SHA, run, input hashes,
witnesses, exclusions, cost and every transition. Keep the prior reviewed
date, revision, review PR link and non-excluded ID statuses in previous.json.
Until clearance leave the review link null and use the pilot. Copy the full
raw observation into snapshot.json, pin its SHA-256, revision and run in
snapshot.lock, then use `just report` and `just check`. A new fixture or
policy requires matching evidence. The tracked files suffice offline even
when hosted artifacts expire. Review the measured code and measurement
scripts before citing any totals as current. Commit automation and budget
forecasts wait for a clean full hosted run. Estimates additionally need two
comparable weekly intervals at sustainable usage.

## Evidence

On a Linux proof runner with the repository toolchains, use `just measure REVISION`
at the measured production revision plus this harness. The argument identifies
the source checkout on runners without Git history. Verify that checkout before
running. The recipe builds the gate CLI and matching gate dumper and a default
release dumper. Each row uses the same flags, compiled profile and standard
limits. Only entry and model vary. No external hints. Each pair uses the same duty on both sides. The imported bound, struct let,
byte wrap and integer operators each depend on reachable state. The fair
visits pair is repeated under an actual constraint that drops the successor 2.

The original evidence.json remains pinned by evidence.sha256. The separate
SHA-256 lock protects the exact run, including the command prefix, common flags,
source hashes, binary hashes, run ID, attempts, request digests and outcomes.
This detects accidental swaps, not coordinated forgery. Review the source
dependence arguments and locks together. The checker emits a receipt only
after replay and audit. We also correlate that receipt to the audit attempt.
Ordinary Rust uses JSON without the cache. Its verdict must agree on the named
duty. A missing comparison is never agreement. Rust lowering rejection is a
separate control, never a checked negative.

A failing run, stale snapshot or disagreement stops regeneration. An explicit
resource limit, unsupported duty, partial answer or unknown reason is open.
Tests do not prove that translation preserves meaning. Independent review of
both the measured revision and measurement code is required before publishing
any totals as current. No corpus fixtures, budgets, proof rules or releases
are changed here.
