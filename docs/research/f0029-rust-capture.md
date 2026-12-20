# Experimental F0029 installed Rust certification

[#585](https://github.com/vrai-lang/vrai/issues/585) checks the actual
answer of a single explicit Rust search on each of the two unchanged
[Lost Update models](../../spock/specs/lost_update.spock) and
[transaction commit at three managers](../../spock/specs/tcommit.spock). B3 retains
the engine observation and checks custody. [B1 and B2](f0029-rust-consumer.md)
establish the verdict on the same rows. See the [private packet contract](f0029-rust-evidence.md).

## Install and check

Use [b3.just](../../formal/experimental/f0029/b3.just) on Linux with Bash,
just, Python 3.11 or newer, the Rust 1.97 toolchain, elan and the version in
[lean-toolchain](../../formal/TypedTLA/lean-toolchain). The
[hosted job](../../.github/workflows/b3.yml) starts with a shallow checkout
and an empty build directory. It restores no Lean or Rust build products.

* `b3-install out` takes a fresh absolute path. It builds the checker,
  exporter and CLI in `out/install`, with Rust build products under `out/target`.
  Keep the host Python and Lean installations in place.
* `b3-integration out` includes installation. It runs the negative controls,
  preserves three private test captures in `out/captures`, checks them against
  the independent #273 collector, damages copies of the installation and
  checks all three selections with the installed CLI. It also runs the
  downstream receipt checks described below. The capture directories
  contain the input and engine streams. The CLI reports in `out/reports`
  are from separate fresh searches. Keep both directories private.
* The hosted job follows `b3-integration out` with `b3-tcommit-repeat out`.
  For separate timings, run `b3-install out` on an empty destination,
  then `b3-check out` and `b3-tcommit-repeat out`. The first installed
  certification in the check is transaction commit. The repeat uses the
  same installation, requires a fresh invocation and packet digest and
  records a second report. Both runs recheck all packet-dependent proofs.
  Child RSS is a process high-water mark, cumulative within each harness
  process. The first call and repeat start in separate harnesses.
* For the experimental [graph reuse measurement](f0029-tcommit-scaling.md#graph-dependent-production-proofs),
  use `b3-install out bundle` on an empty destination. Run
  `b3-bundle-check out`, `b3-check out`, `b3-tcommit-repeat out` and
  `b3-bundle-fallback out` in order. The last gate inserts a newline in
  a temporary source copy. It requires a fresh production proof and
  checks both shifted endpoints of the reported request. The ordinary
  installation still builds the full production proof on every run.
* `b3-reuse-pair out` builds both variants on fresh paths under one
  absolute output directory. It records four isolated strict transactions
  separately from the adversarial tests. Run the four gates above on
  `out/bundle` using this same installation. Keep the reports and builds
  private. `b3-reuse-report out` recomputes the paired measurements
  without running a search. See the [measurement protocol](f0029-tcommit-scaling.md#checkpoints-9-to-12).
* `b3-negative` checks source substitutions, compiled import records,
  process output and response substitutions without launching a search.
  The installed controls also change one byte of the transaction header
  template, then try the edit again with a recomputed manifest and seal.
  Both must fail before search with strict exit 150.
  The bundle gate first requires the intact CLI to pass its embedded
  manifest check and reach the expected scope refusal with deadlock
  enabled. It checks missing files, substitutions and resealed objects
  separately. A generic evidence failure earns no credit.

The binary requires the opt-in Cargo feature `experimental-rust-evidence`.
The strict invocation uses `check`, both `--experimental-certified-run` and
`--experimental-require-certification`, one file and one explicit `--model`.
The ordinary search path stays available. There is no public packet-import
option, proof-only retry or search replay on verification failure.

| Selection | Engine exit | Strict exit | Required receipt |
| --- | ---: | ---: | --- |
| `one_proc` | 0 | 0 | `certified` with a closed three-state cover |
| `two_procs` | 12 | 1 | `certified_violation` with five chronological states and `State::no_lost_update` at occurrence 0, slot 0 |
| `three_rms` | 0 | 0 | `certified` with a closed 34-state cover and `State::consistent` at occurrence 0 |

A capture-only development build has no embedded checker seal. Its
incomplete verdict exits 15 and carries no evidence. A missing or mismatched
installed checker, malformed evidence or failed verification exits 150,
with no claim. When the engine ran, the report retains its separate exit.
The gate checks the process exit, JSON verdict, request identity, result,
source scope, checker digest, invocation nonce and receipt together.

## Issuance and trust boundary

1. The Rust parent freezes the files, import edges, requested selection,
   ordered options, inventory, lowering and settings. It requests a fresh
   one-worker VM run without the verdict cache. It retains the executed
   program, result and streams, then compares the staged cover or trace
   directly with that retained observation before and after verification.
   This excludes even a different legal interleaving with the same failure.
   Trust includes OS process and file isolation, the CLI, the exporter,
   engine instrumentation and capture decoding. Lean cannot observe which
   execution the OS ran or prove the parser faithful to the original bytes.
2. The [installer](../../formal/experimental/f0029/rust_search_stage.py)
   checks the import inventories and the source digest including
   `RustSearchReadiness.lean`, `rust_search_check.py` and its embedded Lean
   wrappers and the [two production proof plans](f0029-rust-consumer.md#installed-proof-selection).
   The [transaction manifest](../../ci/experimental/f0029/anchor.sha256)
   pins `ParametricInput.lean` from the reviewed header repair at `c8dd16959`.
   Between `5ae57aa9a` and `76dbf07fb`, only `front/family/ParametricInput.lean`
   changed in the 390 staged inputs. The fixed-size proof checks the
   packet's own graph and model at three managers.
   The installer compiles 324 shared modules, including the
   [closure proof rules](f0029-tcommit-scaling.md), sequentially into an
   empty directory from the integrated checkout and checks those sources again.
   The manifest binds the source digest, fresh object bytes, local proof
   inputs, interpreter and Lean executable. Cargo embeds the manifest digest
   into the CLI. The CLI checks the inventory and hashes before and after
   verification. This trusts the clean builder, compiler, toolchain libraries
   and OS. A hash of installed objects alone cannot establish which sources
   produced them. No prebuilt objects are distributed. In bundle mode
   the builder also compiles and audits 32 graph-dependent objects.
   The CLI seal covers them, the complete graph, selection, exporter
   digest and transitive project imports. No packet or claim is bundled.
3. The [checker](../../formal/experimental/f0029/rust_search_check.py) stages
   private packet bytes and checks compiled import edges and endpoint axioms.
   On input, [`rustCapture%`](../../formal/experimental/f0029/RustSearchQuote.lean)
   reads `rust-run.json` and uses compiled `Json.parse`, `decode` and
   `ToExpr` to quote the packet and a proposed result. The reply binds
   the SHA-256 digest of the bytes. The kernel does not establish that
   those bytes produced `capture.1`. The general `verify_sound` theorem
   starts from a `Lean.Json` value and is not applied to this input.
   With graph reuse, the checker copies matching sealed objects into
   the private proof directory. The kernel still checks
   [graph and selection equality](../../formal/experimental/f0029/RustFamilyPacket.lean)
   against this packet. A different graph gets fresh elaboration with
   the same proof plan. A damaged installation withholds certification.
4. The issuance gate is `Run.verified : Established capture.1 capture.2`.
   [`align`](../../formal/experimental/f0029/RustSearchLinks.lean) checks
   that deadlock checking is disabled in the scope binding, executed IR,
   translated model and checked machine, and that `Tr.deadlockOf` on the
   recorded frontend agrees with the IR. `Links.inventory` requires this
   check to succeed. The Rust path does not call `driver.py` for it.
5. On output, the `AFTER` wrapper reasserts the issuance theorem's type.
   Lean's compiled `#eval` applies
   [`F0029.RustSearch.response`](../../formal/experimental/f0029/RustSearchReadiness.lean)
   to that same pair and writes `verified.json`. The theorem covers the
   typed capture and result. Both receipts disclose compiled input
   quotation and output rendering under
   `evidence.identity.certification.assumptions`.
   The earlier executable, row and frontend summaries must agree byte for
   byte. JSON encoding, Python comparison and reply transport are trusted too.
6. Only after those checks does Python write `claim.json` with the exact
   packet digest. Rust checks the subprocess success marker, reply digest,
   input, model, nonce, count or named failure, occurrence, physical slot,
   length and inventory before issuing source evidence. Changes to a reply,
   including a resealed contradictory summary, must withhold certification.

## CI-only receipt projection

`ReceiptFor` is a downstream theorem. It has no role in runtime issuance.
For each fresh retained test capture, [the CI consumer](../../formal/experimental/f0029/rust_search_receipts.py)
executes the installed proof path in a new directory, then imports that
capture's `RustSearchVerify.olean` in `RustSearchReceiptControls.lean`.
For transaction commit the test stages [the family controls](../../formal/experimental/f0029/RustFamilyReceiptControls.lean)
under that same module name.
The proof derives `ReceiptFor` from `verified.receipt`, checks the engine-linked
binding and production reading, and excludes the wrong count, occurrence or
slot. `RustSearchStatements.lean` checks the unconditional endpoint and
the CI gate compares all eight statement module inventories with the
[foundation policy](../../ci/experimental/f0029/statements.json).
These inventory checks cannot freeze definitions by themselves.
Extra reading dependencies stay outside the installed manifest.
Separate tests remove the terminal successor with `x = 1` and the state
with all three managers committed from their respective covers. Each test
adjusts the count and requires the installed checker to refuse with
`cover not closed` and no claim. The checker must also reject an altered
occurrence and a selector incompatible with the graph and IR. Rust independently
rejects replacements of complete packets, requests, family and cover rows
against the original child observation.

## Performance evidence plan

Record the full main and candidate SHAs, toolchains, runner, build profiles
and repeat counts. Use the same main snapshot for all comparisons.

* Collect the `spock-perf` gate for the PR and the paired `engine-perf`
  workflow with `base` set to main, `paired_head` set to the candidate and
  at least five repeats on each of JIT and VM. Report paired ranges and
  median absolute deviations, including changes to search counters.
* Run `b3-perf before out` with an independent checkout of main and a fresh
  output path, both absolute. It builds locked release binaries for main,
  candidate with certification disabled and candidate with the feature
  enabled. Check the enabled binary both idle and capturing. Interleave
  orders, verify uncached identical reports and exits, then compare engine
  time, wall time, dispersion and maximum resident memory. Pair active
  capture with the same plain VM and seen-set settings. Its total includes
  snapshotting, export, custody and serialization. Report paired overhead
  separately from the engine's own search timer.
* Use a fresh `b3-integration` run to record the shared Lean compilation
  cost once, installed wall time per model and per-module wall time in
  the retained-capture check. Separate readiness, kernel row proof,
  production translation and final `Run.verified` checking. Lean elaboration
  includes kernel checking, so these phase times do not isolate pure kernel
  CPU. Report child peak RSS and the maximum across phases separately
  from aggregate machine memory. Exclude downstream CI proofs from issuance.
