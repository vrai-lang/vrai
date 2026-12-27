# Language coverage pilot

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
Source fingerprints deliberately over-report changes requiring review.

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

## Evidence

On a Linux proof runner with the repository toolchains, use `just pilot REVISION`
at the measured production revision plus this harness. The argument identifies
the source checkout on runners without Git history. Verify that checkout before
running. The recipe builds the gate CLI and matching gate dumper and a default
release dumper. Each row uses the same flags, compiled profile and standard
limits. Only entry and model vary. No external hints. The graph must contain
only the entry for these examples. A new import requires binding the expanded
graph before extending the pilot.

Inspect the ignored raw.json before proposing it as evidence.json. The separate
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
