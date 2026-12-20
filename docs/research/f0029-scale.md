# Hosted finite cover experiment (#553)

The benchmark uses one explicit Rust VM search per size on a new install
of the experimental B3 checker. It does not issue a receipt. The
[workflow](../../.github/workflows/scale-553.yml) calls the
[baseline recipe](../../ci/experimental/scale/justfile) on GitHub-hosted
Ubuntu 24.04 x64. It records the image revision, CPU, CPU quota, available
memory, toolchains and source revision. Each job starts with an empty build
directory and restores no compiled objects.

## What counts

The [fixture](../../ci/experimental/scale/ring.spock.in) is one cycle with
a checked signed integer counter, an explicit reset, and a user invariant
`Ring::in_range`. Only the two occurrences of the maximum change. At
100, 625, 1,000, 2,500, 5,000 and 10,000 states, the largest counter value
is one less than the count. The last state steps back to the initial one.
This measures cover size at one successor per state. It cannot predict
the cost of arbitrary records or branching factors.

The target is under 60 seconds to verify the fresh 10,000-state cover,
including reading the packet, on a prebuilt installation. The stock kernel
must establish coverage of every IR-reachable state and `IRSafe` on the
actual program and cover. The existing theorem `CertifiedRun.safe` derives
these from `CoverOK`. This includes initialization, assumptions, invariants,
type membership, admitted successor closure and local checks for raw
evaluation errors, excluded candidates, deadlocks and step properties.
This is the **IR cover** component of verification. A full source-model
receipt also needs the other row, production and request proofs.

The test-only Rust collector calls the existing B3 search and custody
checks. It refuses an ineligible executed program per [#608](f0029-continuation-order.md).
The packet hash and fresh nonce are recorded separately. Quotation has
the existing compiled input assumption. No packet, compiled result, or
time measurement acts as a proof of the checker's answer.

## Accounting

* `INSTALL` includes the sealed checker, CLI and exporter. `HARNESS`
  measures building the test-only collector. Runner setup and toolchain
  downloads are separate workflow steps.
* `CAPTURE` is the Rust search plus custody and staging, in milliseconds.
  Only the original packet is used in subsequent phases. The consumer
  compares its digest with the one from the collector.
* `Profile` measures a fresh stock Lean process running diagnostics. Phase
  timers distinguish parsing, decoding, checking uniqueness again, initial
  and row checks, closure, source mapping, independent source safety,
  production preparation and core checks. The component timers are
  diagnostic. They are neither an issuance time nor a kernel verdict.
* `Baseline` times a separate process proving the IR result directly with
  `decide +kernel`, including decoding, quotation and the final proof. The
  first two sizes serve as probes. The harness kills a child above 7 GiB
  RSS or the specified wall deadline. Stops are censored observations.
* The `summarize` recipe reads a single hosted log, compares packet
  digests, rejects reused nonces and missing sizes, and computes differences
  in wall time divided by differences in state count. It leaves gaps across
  stops. The `test-accounting` recipe exercises these rules.
