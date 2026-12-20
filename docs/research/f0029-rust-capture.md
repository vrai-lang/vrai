# Experimental F0029 installed Rust certification

[#585](https://github.com/vrai-lang/vrai/issues/585) checks the actual
answer of a single explicit Rust search on each of the two unchanged
[Lost Update models](../../spock/specs/lost_update.spock), two
[singleton cases](../../spock/crates/spock/tests/fixtures/singleton_search.spock), two Boolean-record swaps and
[transaction commit at three managers](../../spock/specs/tcommit.spock). B3 retains
the engine observation and checks custody. [B1 and B2](f0029-rust-consumer.md)
establish the verdict on the same rows. See the [private packet contract](f0029-rust-evidence.md).

The [#608 eligibility check](f0029-continuation-order.md) suspends new
receipts for Lost Update, transaction commit and both singleton cases
because the executed IR contains action binds. Both swaps remain eligible.
The rows and the existing Lean endpoints remain regression targets.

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
  preserves seven private test captures in `out/captures`, checks them against
  the independent #273 collector, damages copies of the installation and
  checks all seven selections with the installed CLI. It also runs the
  downstream receipt checks described below. The capture directories
  contain the input and engine streams. The CLI reports in `out/reports`
  are from separate fresh searches. Keep both directories private.
* The hosted job follows `b3-integration out` with `b3-tcommit-repeat out`.
  For separate timings, run `b3-install out` on an empty destination,
  then `b3-check out` and `b3-tcommit-repeat out`. The first strict
  search in the check is transaction commit. The repeat uses the
  same installation, requires a fresh invocation and packet digest and
  records a second report. Both runs must withhold certification.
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
| `one_proc` | 0 | 15 | Unsupported continuation, a closed three-state cover |
| `two_procs` | 12 | 15 | Unsupported continuation, five chronological states and `State::no_lost_update` at occurrence 0, slot 0 |
| `three_rms` | 0 | 15 | Unsupported continuation, a closed 34-state cover and `State::consistent` at occurrence 0 |
| `singleton_safe` | 0 | 15 | Unsupported continuation, one state and a self-loop |
| `singleton_bad` | 12 | 15 | Unsupported continuation, only the initial state and `State::terminated` at occurrence 0, slot 0 |
| [`b0_safe`](../../spock/crates/spock/tests/fixtures/b0_safe.spock) | 0 | 0 | `certified` with two states and two requests for `Lamps::exclusive` |
| [`b0_bad`](../../spock/crates/spock/tests/fixtures/b0_bad.spock) | 12 | 1 | `certified_violation` after one exchange, `Lamps::daylight` at occurrence 2, slot 2 |

The singleton cases share the same transition. Reading zero leaves the
register at zero and the program counter at `Read`. The write guard is
false. Only the second selection requires termination in the initial state.
Removing row index 1 leaves both packets unchanged, so the kernel instead
requires rejection of an empty cover with count zero or an empty trace
with the reported invariant name intact.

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
   wrappers and the [three production proof plans](f0029-rust-consumer.md#installed-proof-selection).
   The [transaction manifest](../../ci/experimental/f0029/anchor.sha256)
   pins `ParametricInput.lean` from the reviewed header repair at `c8dd16959`.
   Between `5ae57aa9a` and `76dbf07fb`, only `front/family/ParametricInput.lean`
   changed in the 390 staged inputs. The fixed-size proof checks the
   packet's own graph and model at three managers.
   The installer compiles 381 shared modules, including the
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
checks eligibility. For withheld inputs it checks verifier rejection and
runs the historical proof separately. For the swaps it uses the existing
verifier. Neither test writes a claim. Each test imports that
capture's `RustSearchVerify.olean` in `RustSearchReceiptControls.lean`.
The [transaction controls](../../formal/experimental/f0029/RustFamilyReceiptControls.lean)
and [singleton controls](../../formal/experimental/f0029/RustSingletonReceiptControls.lean)
use that same module name on their respective captures. The Lost Update
and transaction controls require kernel rejection after deleting row
index 1 from the cover (with its count adjusted) or replay. Transaction
commit also checks that the damaged count is 33.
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

### B0 packet controls and costs

The [B0 controls](../../formal/experimental/f0029/RustB0ReceiptControls.lean)
check distinct written occurrences at slots 0 and 1 for one declaration,
a two-state exchange returning to the initial state, and rejection after
removing the successor. A synthetic unused body reaches packet depth 127,
then 128. The latter remains eligible under the language budget but fails
engine admission and returns the precise B0 packet-limit reason. Separate
controls change one source byte, exchange duplicate requests, change a
declaration site, replace a trace origin and change a well-typed field
read in the executed IR. A final proof with only the invocation nonce
changed must fail the kernel's packet equality check.

On two fresh Rust captures, guarded stock Lean with one worker checked the
staged templates against previously built shared modules. Each total sums
eight individual compiler runs including startup. Peak memory is the
largest single process. These measurements exclude the shared build,
search, installation and downstream receipt tests.

| Capture | Verifier wall seconds | B0 provider seconds | Peak MiB | Downstream controls and statements seconds |
| --- | ---: | ---: | ---: | ---: |
| `b0_safe` | 21.52 | 6.97 | 1589 | 4.42 |
| `b0_bad` | 21.38 | 7.00 | 1594 | 4.38 |

The staged proof uses the same input quotation, compiled rendering and
custody assumptions described above. These timings measure a proof on
each captured packet. Fresh sealed installation and CLI results require
the separate host run.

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
