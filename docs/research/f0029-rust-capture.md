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
