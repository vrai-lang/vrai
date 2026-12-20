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
