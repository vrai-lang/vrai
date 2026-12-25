# Experimental F0029 installed Rust certification

[#585](https://github.com/vrai-lang/vrai/issues/585) checks the actual
answer of a single explicit Rust search on each of the two unchanged
[Lost Update models](../../spock/specs/lost_update.spock) and
[transaction commit at three managers](../../spock/specs/tcommit.spock). B3 retains
the engine observation and checks custody. [B1 and B2](f0029-rust-consumer.md)
establish the verdict on the same rows. See the [private packet contract](f0029-rust-evidence.md).

Two [enabled-policy fixtures](../../formal/experimental/deadlock/README.md)
exercise the same endpoint. The default-enabled handshake and explicitly
enabled halt model require initialization, type checks and deadlock in
that order. The other three selections disable deadlock and require only
the first two checks.

The [#608 eligibility check](f0029-continuation-order.md) withholds
receipts for both Lost Update selections, transaction commit and the
handshake because their executed programs contain action binds. Only
the halt fixture in this cohort can issue. All five historical theorem
checks remain required.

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
  preserves five private test captures in `out/captures`, checks them against
  the independent #273 collector, damages copies of the installation and
  checks all five selections with the installed CLI. It also runs the
  downstream receipt checks described below. The capture directories
  contain the input and engine streams. The CLI reports in `out/reports`
  are from separate fresh searches. Keep both directories private.
  For Draft 2020-12 checks with uv, use the [deadlock recipes](../../formal/experimental/deadlock/justfile)
  `closure-schema CAPTURES` and `replay-replies REPORTS` on those directories.
* The hosted job follows `b3-integration out` with `b3-tcommit-repeat out`.
  For separate timings, run `b3-install out` on an empty destination,
  then `b3-check out` and `b3-tcommit-repeat out`. The first transaction
  search and its repeat must both withhold certification. The repeat
  requires a fresh invocation and packet digest for the same IR and
  records a second report.
  Child RSS is a process high-water mark, cumulative within each harness
  process. The first call and repeat start in separate harnesses.
* `b3-negative` checks source substitutions, compiled import records,
  process output and response substitutions without launching a search.
  The installed controls also change one byte of the transaction header
  template, then try the edit again with a recomputed manifest and seal.
  Both must fail before search with strict exit 150.

The binary requires the opt-in Cargo feature `experimental-rust-evidence`.
The strict invocation uses `check`, both `--experimental-certified-run` and
`--experimental-require-certification`, one file and one explicit `--model`.
The ordinary search path stays available. There is no public packet-import
option, proof-only retry or search replay on verification failure.

| Selection | Engine exit | Strict exit | Required observation |
| --- | ---: | ---: | --- |
| `one_proc` | 0 | 15 | Unsupported continuation, three-state cover |
| `two_procs` | 12 | 15 | Unsupported continuation, five chronological states and `State::no_lost_update` |
| `three_rms` | 0 | 15 | Unsupported continuation, 34-state cover |
| `mc` in `two_phase_handshake.spock` | 0 | 15 | Unsupported continuation, four-state cover and enabled deadlock check |
| `halt` in `halt.spock` | 11 | 1 | `certified_violation` for the mandatory deadlock check on three chronological states |

A capture-only development build has no embedded checker seal. Its
incomplete verdict exits 15 and carries no evidence. A missing or mismatched
installed checker, malformed evidence or failed verification exits 150,
with no claim. When the engine ran, the report retains its separate exit.
The gate checks the process exit, JSON verdict, request identity, result,
source scope, checker digest, invocation nonce and receipt together.

The sealed replay route admits the exact `halt.spock` graph only.
Changing its bytes while preserving the trace retains engine exit 11
and returns strict exit 15 without certification. A division-by-zero
guard on the same trace is an engine error and yields strict exit 150.
Unsupported enabled closures **within the capture slice** also return 15
before a verifier launch. The existing [explicit-invariant filter](../../spock/crates/spock/src/certified_strict/search/input.rs#L150-L170)
still returns 150 for inputs outside that slice. Changing this earlier
refusal is out of scope.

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
   wrappers and the [three production proof plans](f0029-rust-consumer.md#installed-proof-selection).
   The [transaction manifest](../../ci/experimental/f0029/anchor.sha256)
   pins `ParametricInput.lean` from the reviewed header repair at `c8dd16959`.
   Between `5ae57aa9a` and `76dbf07fb`, only `front/family/ParametricInput.lean`
   changed in the 390 staged inputs. The fixed-size proof checks the
   packet's own graph and model at three managers. The scalar plan
   reads the same packet and proves both frontend passes without an
   atom domain. The combined installation pins 400 consumer inputs.
   The installer compiles 324 shared modules, including the
   [closure proof rules](f0029-tcommit-scaling.md), sequentially into an
   empty directory from the integrated checkout and checks those sources again.
   The manifest binds the source digest, fresh object bytes, local proof
   inputs, interpreter and Lean executable. Cargo embeds the manifest digest
   into the CLI. The CLI checks the inventory and hashes before and after
   verification. This trusts the clean builder, compiler, toolchain libraries
   and OS. A hash of installed objects alone cannot establish which sources
   produced them. No prebuilt objects are distributed.
3. The [checker](../../formal/experimental/f0029/rust_search_check.py) stages
   private packet bytes and checks compiled import edges and endpoint axioms.
   On input, [`rustCapture%`](../../formal/experimental/f0029/RustSearchQuote.lean)
   reads `rust-run.json` and uses compiled `Json.parse`, `decode` and
   `ToExpr` to quote the packet and a proposed result. The reply binds
   the SHA-256 digest of the bytes. The kernel does not establish that
   those bytes produced `capture.1`. The general `verify_sound` theorem
   starts from a `Lean.Json` value and is not applied to this input.
4. For eligible programs issuance requires `Run.verified : Established capture.1 capture.2`.
   [`align`](../../formal/experimental/f0029/RustSearchLinks.lean) checks
   that the deadlock policy agrees across the scope binding, executed IR,
   translated model and checked machine, and that `Tr.deadlockOf` on the
   recorded frontend agrees with the IR. `Links.inventory` requires this
   check to succeed. The Rust path does not call `driver.py` for it.
5. On output, the `AFTER` wrapper reasserts the issuance theorem's type.
   Lean's compiled `#eval` applies
   [`F0029.RustSearch.response`](../../formal/experimental/f0029/RustSearchReadiness.lean)
   to that same pair and writes `verified.json`. The theorem covers the
   typed capture and result. All receipts disclose compiled input
   quotation and output rendering under
   `evidence.identity.certification.assumptions`.
   The earlier executable, row and frontend summaries must agree byte for
   byte. JSON encoding, Python comparison and reply transport are trusted too.
6. Only after those checks does Python write `claim.json` with the exact
   packet digest. Rust checks the subprocess success marker, reply digest,
   input, model, nonce, result kind and inventory. It checks the closure
   count or retained trace length. A named failure also requires the
   matching predicate, occurrence and physical slot. A mandatory deadlock
   instead requires enabled policy, an empty cover and the checked origin. Changes to a reply,
   including a resealed contradictory summary, must withhold certification.

## CI-only receipt projection

`ReceiptFor` is a downstream theorem. It has no role in runtime issuance.
[The CI consumer](../../formal/experimental/f0029/rust_search_receipts.py)
requires the installed verifier to reject all four bound programs. It
exercises their proof paths separately without writing a claim. It also
checks normal verification on halt. For every test capture it imports that
capture's `RustSearchVerify.olean` in `RustSearchReceiptControls.lean`.
The test stages fixture-specific controls for transaction commit, handshake
and halt under that same module name. On every capture the installed kernel
rejects empty evidence, including a closure with adjusted count zero.
Downstream, each fixture also deletes the second row from its actual cover
or trace and proves rejection with the same model.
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
