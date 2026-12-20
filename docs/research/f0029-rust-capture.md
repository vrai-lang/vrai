# Experimental F0029 Rust capture design

B3 implementation notes for [#585](https://github.com/vrai-lang/vrai/issues/585).
The [interface](f0029-rust-evidence.md) and [schema](f0029-rust-evidence.schema.json)
are frozen at `b015b197f`. These are design decisions and acceptance
tests to implement. No capture or certification is claimed here.

## 5. Select the installed path before search

Build the experimental B3 installation with a dedicated opt-in Cargo
feature on `spock-cli` that enables `experimental-certified-run`. In
that build dispatch the existing **strict pair** of flags in
[`check`](../../spock/crates/spock/src/main.rs#L586-L603) to a new
`certified_strict` submodule. Keep the legacy installation on its
current feature set. Choose the path in the binary so removing a checker,
changing a working directory or supplying a different file cannot select
a weaker checker. Preserve ordinary check, observation-only and proof-only
dispatch. No additional CLI spelling goes into the #581 classifier.

The Rust parent owns the invocation from selection through reporting.

1. Retain the original OS arguments and working directory. Read the
   supported long options in order, including both strict flags, model
   and any explicit root. Preserve each value even with the equals form.
   Cross-check against the CLI's parsed selection. Reject conflicts,
   extra inputs, ambiguous tokenization and lossy text conversion.
   Never derive `options` from the collector's filtered arguments.
2. Validate the original file and directory spellings with the filesystem
   before path normalization. Check the canonical entry under the resolved
   root and keep both spellings for revalidation. Apply the [existing
   selection rules](../../spock/crates/spock/src/certified_strict.rs#L285-L317)
   including the default root. Reject path aliases that cannot round trip.
3. Generate a fresh nonce in the parent. Pin the installed executable,
   inventory exporter, build and verifier inputs under the installation
   root. Keep the expected capability and reviewed inputs independent
   of the submitted evidence. An installation built for capture alone
   cannot issue. Damage to a verifier advertised as installed is an
   evidence failure.
4. Consume that selection once to launch the explicit search. Only the
   owning parent retains the raw process output. No path accepts a saved
   packet, re-enters selection or launches a replacement search.

Test both installation profiles and the ordinary build. In the B3 build
exercise both model names, reordered options, an explicit root and
equals-form values. Check that changing the *recorded* order alone
fails against a retained call even when the effective settings match.
Include file followed by slash, dot or parent traversal, a symlink
followed by parent traversal, and a changed root target. Refuse or
select the filesystem's actual target, never a lexical substitute.

## 6. Freeze sources, lowering and obligations

Use the [collector's freeze protocol](../../spock/crates/spock/src/certified_run.py#L106-L137)
with the strict CLI's independent [local lowering](../../spock/crates/spock/src/certified_strict.rs#L330-L414).
Keep the original graph, private snapshot and checker work directory
separate. A temporary directory owns the copies until the last comparison,
including on refusal.

| Stage | What the parent retains and checks |
| --- | --- |
| Original | Resolve the selected entry and read every reachable UTF-8 file byte for byte. Record root-relative file names, ordered file table and sorted resolution edges including use spans and resolved items. Compare the independently loaded program and [inventory export](../../spock/crates/spock_types/examples/surface_ast_dump.rs#L112-L141). Reject duplicate paths, escaping imports and a missing or ambiguous selection. |
| Snapshot | Copy only those bytes under the same root-relative names. Export again with the fixed environment and load through `spock_types::load_entry` with `Constants::Bound`. Require identical graph including AST spans, files, edges, model list, selected bindings, inventory and program. Normalize only the file table's root prefix. |
| Child | Search in the snapshot. Compare every observed import read to the retained file map. Require each completed graph read to account for its own imported files and edges. Check the observed entry bytes, selected model, program and bindings before constructing the packet. |
| Return | Re-resolve the original arguments, re-export and lower again. Compare the original and snapshot bytes, paths, edges, full program, inventory, options and pins to the parent record. Repeat after the checker exits. A new file shadowing an imported item can change an edge without changing any retained bytes. |

The exporter emits binding events for *all* models it can lower.
Require exactly one for the selected model. Compare the full tuple
`[model, consts, types]` to the parent's program and later to the
child's program. An empty CLI override map says nothing about the
model's concrete atom sets. In [lost_update](../../spock/specs/lost_update.spock)
the two requests name the same declaration but bind different sets.

Construct the [typed inventory](../../spock/crates/spock_report/src/evidence.rs#L409-L460)
from the parent's program before launch. Check indices before narrowing.
Match each IR function to its declaration using the file table and byte
span. Compare the ordered qualified names with the selected export.
Retain the entire graph for the consumer to resolve written occurrences.
Include initialization and type checks explicitly. Refuse out-of-slice
obligations or ignored settings before projecting the inventory.

Test against a second model with the same predicate, a changed guard
with the same state count, a byte-only edit, changed import resolution,
and a list with the same declaration in positions zero and two.
For each substitution keep the original parent record and recompute
all sender-controlled hashes. Compare the underlying objects as well
as their digests.

## 7. Observe one explicit search

Retain the exact [collector child arguments and environment](../../spock/crates/spock/src/certified_run.py#L106-L113)
in the parent. Start the pinned executable in the private snapshot with
a cleared environment plus that allowlist and fresh `VRAI_CAPTURE`.
Capture both streams concurrently and keep the actual process status.
On timeout or interruption terminate and reap the child. Never infer
the process exit from JSON. Preserve the streams until final comparison.

Reuse the #273 event stream. Check event multiplicity and order by
producer, including each group of import reads ending in `edges`.
Reject malformed, unknown or duplicate singleton events, trailing
data, duplicate JSON keys and lossy conversions. Keep ordinary diagnostics
as bytes in the capture digest.

| Observation | Independent comparison |
| --- | --- |
| One [input](../../spock/crates/spock/src/suite/run.rs#L250-L257) | Match entry, root, model and exact source to the parent. Check all graph reads as in section 6. |
| One new private execution event | At [`search::run`](../../spock/crates/spock_engine/src/search.rs#L1773-L1838), before compilation, observe the post-lowering program, its `total_actions`, mode, backend and effective search options. Require plain check on the VM with the frozen options. |
| Zero or more [frontier rows](../../spock/crates/spock_engine/src/search.rs#L2115-L2130) | On success require a nonempty duplicate-free cover of size `distinct` in capture order. On violation require zero cover rows. No extra retention or instrumentation inside expansion. |
| One [result and IR](../../spock/crates/spock/src/suite/run.rs#L333-L352) | Match nonce, file table, selected model and full settings including cache and GPU. Require fresh execution. Decode `spock_engine::Report` and `spock_ir::Program` with exact serialized field checks. |
| One public report | Reconcile the [CLI projection](../../spock/crates/spock/src/suite/report.rs#L329-L365) with the typed outcome, exit, counters, plain seen set, depth series, unchecked list, predicate and entire rendered trace. Public timing is a measurement. No floating-point value enters the packet. |

The [suite event](../../spock/crates/spock/src/suite/run.rs#L347-L350)
serializes the **loaded** program after search returns. The engine
can [transform it](../../spock/crates/spock_engine/src/search.rs#L859-L874)
and [lower properties](../../spock/crates/spock_engine/src/properties.rs#L336-L361)
before compilation. Check the actual compiler input against both the
loaded and independently lowered program. [Serde skips the total
action list](../../spock/crates/spock_ir/src/lib.rs#L104-L110), so compare
the observed list to both the parent's list and `compute_total_actions`
on the decoded IR. Fail closed on disagreement. Keep this event inside
the opt-in collector and its raw stream digest. The wire program stays
unchanged. Compilation and process observation remain trusted.

Only `Ok` with exit 0 or `InvariantViolated` with exit 12 can produce
a packet. For the latter, retain the observed identity together with
the qualified name and raw trace. Form each tagged row from the program's
state type and the corresponding trace fields. Keep order and repeats.
Never rebuild a row from displayed JSON. Keep labels and arguments as
observations outside the state-path theorem.

For checkpoint 12 compare the retained streams from each unchanged
selection with the [existing collector reader](../../spock/crates/spock/src/certified_run.py#L172-L219)
on the same invocation. Supply its expected inputs from the pre-search
snapshot. This is a cross-check without another search. Test missing
and doubled execution events, a changed total action list, a cache hit,
a forged exit and a changed public trace even with a fresh stream digest.
