# Hosted finite cover experiment (#553)

The [workflow](../../.github/workflows/scale-553.yml) runs the
[`issue` recipe](../../ci/experimental/scale/justfile) twice on separate
GitHub-hosted Ubuntu 24.04 x64 runners for [CP11](#driver-integration-cp11)
and [CP12](#driver-integration-cp12).
Each job starts with an empty build directory, restores no compiled
objects and builds an isolated installation from frozen B0. It attempts
installed receipt issuance for the two-state control and the 625-state
Boolean rotation. Each input uses one Rust VM search.

At [CP9](#driver-integration-cp9) a separate `rows` job proved the generic
driver components on the integer ring at 100 and 625 states.
The `source-only` recipe isolates source verification
and `rotation` runs the CP7 B0 probe. Only the `issue` job produces
receipts. The `baseline`, `chunked` and `parallel` recipes retain the
earlier comparisons. The `specialized` recipe retains the six-size IR proof.

[Second series CP12](#specialized-decoder-second-series-cp712)
met the experimental IR target in 43.947 s with four kernel processes
and in 50.947 s with three on the same 10,000-state packet.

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
  measures building the test-only collector. `PROBE_SETUP` measures building
  the quotation helper. It imports the B3 decoder and does not read a packet.
  Runner setup and toolchain downloads are separate workflow steps.
* `CAPTURE` is the Rust search plus custody and staging, in milliseconds.
  Only the original packet is used in subsequent phases. The consumer
  compares its digest with the one from the collector.
* `Profile` measures a fresh stock Lean process running diagnostics. Phase
  timers distinguish parsing, decoding, checking uniqueness again, initial
  and row checks, closure, source mapping, independent source safety,
  production preparation and core checks. The component timers are
  diagnostic. They are neither an issuance time nor a kernel verdict.
* `Baseline` times a separate process proving the IR result directly with
  `decide +kernel`, including decoding, quotation and the final proof.
  `Startup` loads the same imports without the packet. `KernelProfile` at
  100 and 625 states measures separate commands in a third process, with
  asynchronous elaboration off. The isolated checks repeat context loading
  and include a separate uniqueness proof outside `CertifiedRun.cover`.
  They should not be added to the whole-proof time.
* The harness samples Linux `VmHWM` at about 20 ms intervals and kills
  a child above 7 GiB RSS or the wall deadline (90 s for a kernel run,
  140 s for diagnostics). Stops are censored observations. The surviving
  phases of a stopped process provide diagnostic data only.
* The `summarize` recipe reads a single hosted log, compares packet
  digests, rejects reused nonces and missing sizes, and computes differences
  in wall time divided by differences in state count. It leaves gaps across
  stops. The `test-accounting` recipe exercises these rules.

## First observation

[Run 50694977892](https://github.com/vrai-lang/vrai/actions/runs/50694977892)
at `cc74fb0ab` **failed**. A rewrite in the proof wrapper missed an
unreduced match after context loading at 100. The kernel process at 625
reached the 7 GiB stop after 20.736 s. Neither produced an accepted proof.
The six independent Rust captures and executable profiles did finish.
All reported true for IR, source and core. This first run took 1,000.18 s
to build the installation (541.20 s for 297 Lean modules) and 30.85 s to
build the harness. It used GitHub's Ubuntu 24.04.5 image `20261129.29.1`,
Xeon Platinum 8573C, four logical CPUs, 16,366,484 KiB RAM, Lean 4.37.0
(`8ace68f13`), Rust 1.97.1 and Python 3.12.3.

| States | Capture s | Executable profile s | Added µs/state | Decode s | Shape s | IR closure s | Source s |
| ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 100 | 2.144 | 0.505 | | 0.010 | 0.001 | 0.004 | 0.008 |
| 625 | 2.129 | 0.808 | 577 | 0.068 | 0.058 | 0.071 | 0.118 |
| 1,000 | 2.162 | 1.250 | 1,179 | 0.166 | 0.153 | 0.171 | 0.262 |
| 2,500 | 2.229 | 4.792 | 2,361 | 0.949 | 0.929 | 0.957 | 1.392 |
| 5,000 | 2.321 | 17.390 | 5,039 | 3.826 | 3.804 | 3.741 | 5.387 |
| 10,000 | 2.495 | 67.023 | 9,927 | 15.153 | 15.290 | 14.656 | 21.146 |

At 10,000, these four phases accounted for 66.246 s (98.84%). All four
grew about fourfold when doubling from 5,000 states. IR local checks took
0.158 s, the core check 0.102 s and JSON parsing 0.005 s. The residual
outside the phase timers ranged from 0.454 to 0.473 s.

* [Decode](../../formal/experimental/f0029/RustSearchPacket.lean) and
  [row shape](../../formal/experimental/f0029/RustSearch.lean) each
  ask for list uniqueness. A complete pairwise pass over 10,000 unique
  elements has 49,995,000 pairs. The decode timer also includes wire and
  graph checks, so its whole cost cannot be charged to uniqueness.
* [IR closure](../../formal/Certificate273/IRClosure.lean) resolves each
  target with `findIdx` and reads indexed elements of a linked list.
  [Source closure](../../formal/experimental/semantics/SemCheck.lean)
  tests list membership while checking successors and diagnoses. The
  cycle's targets permute the whole cover. One linear lookup per target
  costs 50,005,000 element comparisons in either representation at 10,000.
  This count follows from the fixture, independently of enumeration order.

## CP6 reassessment

[Run 50697204865](https://github.com/vrai-lang/vrai/actions/runs/50697204865)
at `0979c5950` passed the measurement gate and log scan. **Only 100
states completed the kernel check. The 10,000-state target remains open.**
The wrapper now reduces the match before the rewrite. The same six inputs
ran in a clean checkout with six fresh packet hashes and invocation IDs.
The 100-state theorem used only `propext`, `Classical.choice` and
`Quot.sound`. Dropping the last row from the decoded 100-state input
gave `cover not closed` at the semantic check, independently of custody
or the declared row count.

The runner again used GitHub's Ubuntu 24.04.5 x64 image `20261129.29.1`
and the same toolchains. This time it exposed an AMD EPYC 9V74, four
logical CPUs (two cores, two threads each), and 16,367,504 KiB RAM.
Neither run exposed a separate cgroup quota in the checked files. The
jobs used a single Lean thread per measurement, sequential child processes
and fresh working directories. Absolute differences across these two CPUs
are not a speedup measurement.

* Cold installation took **906.00 s** (297 Lean modules in 510.428 s,
  peak installation RSS 1,756,400 KiB). The collector harness took
  26.26 s and the quotation helper 0.46 s. None read a capture.
* Import-only time was **0.445 to 0.466 s**. Rust capture including
  custody cost 1.865 to 2.426 s. The packet grew from 12,175 to 308,285
  bytes. Each timed proof started again from that size's packet on disk.

| States | Capture s | Executable s | Added µs/state | Kernel result | Wall s to result or stop | Kernel process peak GiB |
| ---: | ---: | ---: | ---: | --- | ---: | ---: |
| 100 | 1.897 | 0.545 | | proved | 3.740 | 2.172 |
| 625 | 1.865 | 0.868 | 615 | memory stop | 18.156 | 7.001 |
| 1,000 | 1.886 | 1.353 | 1,293 | memory stop | 17.888 | 7.004 |
| 2,500 | 1.977 | 5.165 | 2,541 | memory stop | 19.497 | 7.002 |
| 5,000 | 2.144 | 18.580 | 5,366 | memory stop | 22.000 | 7.008 |
| 10,000 | 2.426 | 72.771 | 10,838 | memory stop | 35.195 | 7.006 |

The marginal column is for executable diagnostics. No two whole kernel
proofs completed, so a whole-proof slope cannot be estimated. The
35.195 s observation is time to a memory stop and earns no timing credit.
At 10,000 the executable profile peaked at 1.332 GiB. Source closure
took 22.462 s, decode 16.856 s, shape 16.759 s and IR closure 15.859 s,
again 98.85% combined. Local IR checks took 0.161 s and core checking
0.109 s. Only decode and the IR work are on the timed IR proof path.

| Separate kernel commands | 100 states | 625 states |
| --- | ---: | ---: |
| Decode and quote | 0.051 s | 0.291 s |
| Initialization | 0.009 s | 0.011 s |
| Local checks of all rows | 0.863 s | 5.793 s |
| IR closure | 2.460 s | stopped here |
| Uniqueness in isolation | 1.370 s | unreached |

The kernel bottleneck is **IR closure**. It was the largest term at
100. At 625 the command immediately after the row marker hit the memory
guard before writing the closure marker, 23.625 s into that process.
The executable source and duplicate scans cannot explain this stop.
One uniqueness scan runs in decoding, but the separate kernel uniqueness
command follows closure. Local row proofs alone cost an additional
**9.39 ms/state** between the two probes. Even perfect membership would
leave that sequential slope above the entire 6 ms/state budget at 10,000.
This is a two-point diagnostic, not a lower bound on other proof methods.

### Proposed CP7–12 test

1. Prove a sufficient condition for the existing
   `Certificate273.closure c xs = true` from full-value membership of
   every oracle start and admitted successor in the exact quoted rows.
   Discharge graph lookup once with `findIdx` correctness and
   `LeslieSim.allIdx_of_get`. Check actual successor values against
   indexed witnesses, using structural equality even on a matching key.
   A missing successor, an invalid index or a changed row must fail.
2. Split row work into bounded kernel proofs, combining the membership
   and raw local obligations to share successor evaluation. Test limited
   concurrency against the same aggregate memory budget. Reassemble
   `CertifiedRun.CoverOK` on the full list and apply `CertifiedRun.safe`.
   Keep the shared decoder, order check, graph and actual packet unchanged.
   With the current 16.856 s decode and 0.445 s startup, the remaining
   budget including quotation and composition is about 4.27 ms/state.
3. Repeat all six sizes and controls on a new hosted installation.
   Report any residual gap to 60 s independently of a memory improvement.
   A faster shared uniqueness check would need coordination with the
   packet owner. Source membership would be additional work for a full
   receipt. These observations do not require a new trusted evaluator.

## Indexed closure and chunk assembly (CP7–10)

The [CP8 hosted check](https://github.com/vrai-lang/vrai/actions/runs/50702146299)
at `c9ebf6e0a` established [`closure_of_mem`](../../formal/experimental/scale/Indexed.lean).
It proves the existing `Certificate273.closure` Boolean accepts, including
the original graph's first-occurrence lookup, bound and value checks.
A witness is a pair of natural numbers indexing a block and then a row.
Both lookups must succeed. `Val.eqB_sound` proves equality of the entire
value, including nominal identity. The algorithm traverses the evaluator's
list and the witnesses together and requires both to end simultaneously.
It accepts repeated edges with matching witnesses. The
[controls](../../formal/experimental/scale/IndexedControls.lean) include
two atoms with the same ordinal and different nominal types that compare
equal under the ordinary IR ordering.

The [CP9 hosted check](https://github.com/vrai-lang/vrai/actions/runs/50702350352)
at `c9e00c5f2` rebuilt the 149 dependencies and checked
[`assemble` and `safety`](../../formal/experimental/scale/Chunks.lean).
All four audited theorems used only standard axioms. The suffix argument
leaves no unchecked tail. Reassembly requires the flattened table to equal
the original ordered packet rows, including their multiplicities. The
separate `CertifiedRun.row` premise still checks raw errors and local safety
even when the admitted-edge oracle filters candidates. The proof also
requires the assumptions, successful initialization and all admitted starts.
Its conclusions are `CertifiedRun.CoverOK`, then the original
`CertifiedRun.safe` result for that same program and list.

The [scheduler](../../formal/experimental/scale/Schedule.lean) runs in
each fresh Lean process. It uses the original decoder and quotes the
program and rows directly. It walks those rows to propose addresses with
a tree map. It never adds states or searches for a closed set. The kernel
checks its output. An ordering collision may cause a refusal.

The [chunked recipe](../../ci/experimental/scale/justfile) uses 64 rows
per theorem and two Lean workers in one address space. Each measurement
gets a new process. The 7 GiB guard counts the monitor and both workers
together. The reported aggregate is the conservative sum of Linux peak
RSS for the monitor and its one child. The 90 s deadline remains in force.
The timer includes the Python preflight over all six packet hashes, proof
file generation, Lean startup, decoding, scheduling, quotation, kernel
checking and axiom output through Lean exit. Controls and installation
run separately. The paired local-only control repeats the preflight and
quotation and proves the original `CertifiedRun.row` checks in identical
blocks. It cannot supply an endpoint. Differences between full and local
runs also include composition and audit overhead and run-to-run noise.

### CP10 measurements

[Run 50705425866](https://github.com/vrai-lang/vrai/actions/runs/50705425866)
at `ef2a76ce9` passed on the Ubuntu 24.04.5 image `20261129.29.1`,
AMD EPYC 9V74, four logical CPUs, 16,367,500 KiB RAM, Lean 4.37.0,
Rust 1.97.1 and Python 3.12.3. A preceding attempt at `76fedbc30`
failed to compile the timer and gave no kernel measurements. The fresh
installation took 973.16 s including 557.834 s for 297 shared modules.
The capture harness took 28.97 s and the five probe modules 1.93 s.
Only the three smaller sizes were checked at this checkpoint.

| States | Chunks | Rust capture s | Full proof s | Of which decode, plan and quote s | Aggregate GiB | Local only s | Local only GiB |
| ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 100 | 2 | 1.925 | 1.502 | 0.079 | 1.520 | 1.351 | 1.482 |
| 625 | 10 | 1.886 | 7.067 | 0.491 | 1.561 | 6.264 | 1.548 |
| 1,000 | 16 | 1.903 | 11.476 | 1.000 | 1.623 | 9.667 | 1.559 |

The full and local commands matched the capture digests. All proofs used
only standard axioms. On the genuine 100-state packet, the
[controls](../../formal/experimental/scale/PacketControls.lean) proved
the unchanged first row passes and that the following four mutations
fail the same check. They omit a successor witness, remove the target
table, use a block index equal to the block count, and substitute Boolean
values at the original addresses. The controls took 0.605 s separately.

The memory stop condition did not fire. From 625 to 1,000 the full
slope was **11.76 ms/state** and the local-only slope was **9.07 ms/state**.
After subtracting the respective decode, plan and quote timers those slopes
were 10.40 and 8.01 ms/state. By comparison the sequential CP6 local
command slope was 9.39 ms/state. The paired process has additional import,
audit and scheduling costs. Its local-only wall time was 84.2% of the
full time at 1,000 states. This leaves even the local control above
6 ms/state. The remaining experiment keeps the same guards and records
child CPU time to distinguish nominal worker count from actual parallelism.

## Six-size repeat (CP11–12)

**The stock kernel proved 5,000 states in 56.849 s. The 10,000-state
cover missed the 60 s target and remained unproved at the 90 s stop.**
Both the full attempt and its separate local-only control ran out of
time. Neither approached the 7 GiB aggregate memory guard.

[CP11](https://github.com/vrai-lang/vrai/actions/runs/50707744399)
at `3cbffee6c` completed 2,500 states, then failed at the 5,000-row
packet definition with a recursion-depth error. The emitted axiom reports
could not establish a successful run. CP12 made the packet definition
`noncomputable` to omit executable code generation. Its literal, original
decoder, kernel proofs, worker count and all limits stayed the same.

[CP12](https://github.com/vrai-lang/vrai/actions/runs/50710108657)
at `12933c538` passed the measurement gate and log scan on GitHub-hosted
Ubuntu 24.04.5 x64, image `20261129.29.1`, AMD EPYC 9V45, two cores,
four logical CPUs and 16,367,500 KiB RAM. The toolchains matched CP10.
Cold installation cost **835.67 s** and peaked at 1,757,548 KiB, including
450.633 s for 297 shared modules. Building the collector cost another
28.07 s and building the five probe modules cost 1.91 s. Each subsequent
attempt began with a fresh process and included reading the packet.

| States | Rust capture s | Full wall s | Full prep s | Full peak GiB | Local wall s | Local prep s | Local peak GiB |
| ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 100 | 1.666 | 1.509 | 0.022 | 1.516 | 1.344 | 0.023 | 1.477 |
| 625 | 1.688 | 7.252 | 0.091 | 1.547 | 5.807 | 0.091 | 1.513 |
| 1,000 | 1.683 | 10.610 | 0.185 | 1.551 | 8.899 | 0.183 | 1.526 |
| 2,500 | 1.769 | 28.765 | 0.894 | 1.593 | 22.799 | 0.936 | 1.570 |
| 5,000 | 1.902 | 56.849 | 3.410 | 1.698 | 45.396 | 3.339 | 1.622 |
| 10,000 | 2.193 | stopped 90.108 | 13.067 | 1.823 | stopped 90.101 | 13.743 | 1.761 |

Prep is the included decode, plan and quote interval. Peak is aggregate
RSS through exit or forced stop. Wall time to stop includes teardown.
The six distinct Rust invocations supplied the same packet bytes to both
arms at each size. All five completed full proofs reported both
`covered` and `verified` with standard axioms only. The retained-row
control and all four rejection controls passed in 0.614 s separately.
The hosted run also passed all 13 accounting tests. No timeout receives
proof credit.

| Added states | Full ms/state | Local ms/state | Full less prep ms/state | Local less prep ms/state |
| --- | ---: | ---: | ---: | ---: |
| 100 to 625 | 10.94 | 8.50 | 10.81 | 8.37 |
| 625 to 1,000 | 8.96 | 8.25 | 8.70 | 8.00 |
| 1,000 to 2,500 | 12.10 | 9.27 | 11.63 | 8.76 |
| 2,500 to 5,000 | 11.23 | 9.04 | 10.23 | 8.08 |

The local-only process took **79.9%** of full wall time at 5,000. Its
last completed interval still cost 8.08 ms per added state after removing
prep, above the 6 ms total allowance. This paired estimate includes
per-block proof and audit work. The CP6 isolated row slope was 9.39 ms
on another runner. No completion slope can be inferred at 10,000.
There, full prep alone consumed 13.067 s, leaving at most **4.69 ms/state**
for everything else. Two workers yielded little observed overlap. Lean
child CPU seconds divided by wall seconds ranged from 1.000 to 1.014 in
the full runs and 0.988 to 1.009 in the local runs.

The next bounded test would check disjoint groups of blocks in separate
stock kernel processes against one fresh packet module, measuring module
creation, imports and the final join in the same wall and aggregate RSS
budget. The join must still require every block and the equality to the
original packet rows. Even perfect two-way overlap of the last full
10.23 ms/state residual would cost about 5.11 ms/state, above 4.69.
That comparison is a planning estimate. It motivates profiling repeated
row evaluation and the shared decoder's uniqueness check alongside any
parallelism test. Changing the decoder requires coordination with its
owner. The experiment makes no change to issuance or trust.

## Independent kernel processes, second series CP1–6

[Hosted run 50715778936](https://github.com/vrai-lang/vrai/actions/runs/50715778936)
at `e65ebf731` proved **all six IR covers**. The 10,000-state proof
took **85.980 s**, missing the 60 s target. The intended consumer is the
experimental Rust search driver's IR closure stage. The driver still
requires the other premises of `Run.verified` to issue a receipt.

The [parallel recipe](../../ci/experimental/scale/justfile) charges
one invocation for packet preflight, generating and compiling one fresh
`Seed` module from the Rust observation, separate single-worker kernel
processes checking disjoint round-robin groups of blocks, and the final
kernel join. The join imports all those objects and uses the [same
proof terms](../../ci/experimental/scale/chunks.py) as the single-process
baseline. It still proves the original ordered list satisfies
`CertifiedRun.CoverOK` and derives coverage and safety via `CertifiedRun.safe`.
There is no saved proof cache between invocations. The controller
fingerprints the input, generated sources and fresh objects in a private
directory and rechecks them across stages. It requires successful child
exits and standard-only axiom reports for the blocks and both endpoints.
The packet comes from the same decoder and quotation boundary as before.

The [monitor](../../ci/experimental/scale/process_budget.py) charges
the maximum across stages of the sum of all sibling RSS peaks, including
any already finished siblings, plus its own peak. This conservatively
counts shared pages once per process. The 7 GiB limit and 90 s deadline
apply to the whole attempt. At 100 states only two blocks exist, so only
two processes ran in the group stage. Each other main sample used three.

GitHub-hosted Ubuntu 24.04.5 x64 image `20261129.29.1` exposed an AMD
EPYC 7763 with two cores, four logical CPUs and 16,367,492 KiB of RAM.
Lean 4.37.0 and Rust 1.97.1 were unchanged. Cold installation took
1,293.55 s (297 shared modules in 743.299 s), the Rust test harness
36.68 s and the probe modules 2.41 s. The four earlier corruptions and
their retained-row control passed separately in 0.781 s. All 17
accounting and generator tests passed. Each of the six Rust nonces was
different. All eight timed proofs matched the corresponding packet digest.

| States | Capture s | Seed s | Groups s | Join s | Total s | Added ms/state | Aggregate GiB |
| ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 100 | 2.465 | 0.597 | 1.469 | 0.576 | 2.667 | | 2.779 |
| 625 | 2.245 | 0.714 | 4.951 | 0.617 | 6.310 | 6.94 | 4.376 |
| 1,000 | 2.266 | 0.857 | 7.249 | 0.692 | 8.827 | 6.71 | 4.445 |
| 2,500 | 2.390 | 2.032 | 16.278 | 0.846 | 19.189 | 6.91 | 4.436 |
| 5,000 | 2.577 | 6.367 | 32.059 | 1.142 | 39.608 | 8.17 | 4.394 |
| 10,000 | 2.918 | 22.052 | 62.098 | 1.783 | 85.980 | 9.27 | 4.412 |

On the same 2,500-state packet, one, two and three group processes took
37.395, 21.328 and 19.189 s end to end. Aggregate peaks were 1.500,
2.895 and 4.436 GiB. In the 10,000-state group stage, 179.861 CPU
seconds over 62.098 wall seconds show actual overlap. The single-process
CP12 numbers came from a different CPU and cannot establish this speedup.

### Residual work

[Six independent kernel commands per block](../../ci/experimental/scale/Costs.lean)
on 625 rows isolated the following costs, in ms/state. Timers exclude
imports and run synchronously. These commands cannot issue a verdict.

| Predicate | Good including predicate | Raw action cardinality | Local row | Admitted edges and targets | Combined piece |
| ---: | ---: | ---: | ---: | ---: | ---: |
| 3.98 | 5.60 | 5.43 | 12.13 | 7.78 | 13.53 |

Local and edge checks both mention successor evaluation. Combining them
added 1.40 ms/state to local alone, well below the separately measured
7.78. Summing standalone timings overstates the saving available from
factoring repeated evaluations. These timings do not count reductions.

The [decoder experiment](../../ci/experimental/scale/Uniqueness.lean)
repeated exactly `decide xs.Nodup` after normal decoding. At 2,500, 5,000
and 10,000 states the isolated check took 1.260, 5.155 and 20.493 s,
versus 1.296, 5.208 and 20.385 s for the entire decoder in independent
timings. A diagnostic tree of structural collision buckets took 0.036,
0.080 and 0.170 s. Every size rejected a duplicate at unchanged length
in both the decoder and the diagnostic. Different nominal atoms sharing
an ordinal stayed distinct. This observation is insufficient to replace
the decoder's check.

**CP6 reassessment.** From 5,000 to 10,000, seed cost grew by
3.14 ms/state, groups by 6.01 and join by 0.13. Eliminating even 20 s
of preparation alone would miss the target on this run. Test a fourth
group under the same aggregate limit and a proved collision-safe
specialization of just the uniqueness decision, preserving the result
of the entire shared decoder on arbitrary inputs. Keep the production
checker, its pins and the reviewed block proofs unchanged.

## Specialized decoder, second series CP7–12

**10,000 states proved in 43.947 s at 5.937 GiB aggregate.** The
[hosted run](https://github.com/vrai-lang/vrai/actions/runs/50720389944)
on `ad905e019` used the original Rust packet, the stock Lean 4.37.0
kernel and the unchanged `CoverOK` and `CertifiedRun.safe` proofs.
This single run of the ring fixture meets the IR cover target. Its
times do not predict every hosted CPU, branching model or full receipt.

### What changed

* [Unique.check_eq](../../formal/experimental/scale/Unique.lean)
  proves the indexed uniqueness test equals `decide xs.Nodup` for
  every list and every key function. A hash map locates a bucket.
  Equality in that bucket is structural. Even assigning all values to
  a single key preserves the result, though it loses the speedup.
* [ExactDecode](../../formal/experimental/scale/ExactDecode.lean)
  unfolds the shared Rust packet decoder and rewrites only that decision.
  `exact_decode` proves identical success or error, including the full
  result, for every JSON input. It requires no injectivity assumption
  about the chosen serialized key. The production decoder and its pins
  are unchanged. The first [preflight](https://github.com/vrai-lang/vrai/actions/runs/50719462381)
  failed on a deprecated conditional rewrite name. The
  [corrected run](https://github.com/vrai-lang/vrai/actions/runs/50719585223)
  rebuilt 183 dependencies. Both theorems used only standard axioms.
* The [scheduler](../../formal/experimental/scale/Schedule.lean) can
  quote that specialized result through the same continuation check.
  Each [timed attempt](../../ci/experimental/scale/shards.py)
  builds its own fresh packet object. Up to four processes check the
  same 64-row blocks as before. Neither guard changed. The join requires
  every block, exact ordered rows and initialization. There was no
  change to the trusted input quotation or use of execution as proof.

### Timings

The runner exposed an AMD EPYC 9V74, two cores, four logical CPUs,
16,367,500 KiB of RAM, Ubuntu 24.04.5 x64 image `20261129.29.1`,
Rust 1.97.1 and Python 3.12.3. Cold installation took **936.36 s**
(297 shared modules in 531.654 s, installation peak 1,762,284 KiB).
The Rust test collector took 26.77 s to build and the seven probe
modules took 3.55 s. All three costs are separate from fresh verification.
The timer includes preflight, generating the packet and group modules,
checking their integrity, kernel work and auditing through the final join.
At 100 states there were only two blocks to check.

| States | Rust capture s | Fresh module s | Groups s | Join s | Total s | Added ms/state | Aggregate GiB |
| ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 100 | 1.896 | 0.479 | 1.123 | 0.458 | 2.078 | | 2.850 |
| 625 | 1.866 | 0.519 | 3.299 | 0.500 | 4.339 | 4.31 | 5.965 |
| 1,000 | 1.887 | 0.540 | 4.614 | 0.530 | 5.705 | 3.64 | 5.894 |
| 2,500 | 1.982 | 0.631 | 10.853 | 0.643 | 12.152 | 4.30 | 5.950 |
| 5,000 | 2.151 | 0.825 | 20.388 | 0.836 | 22.079 | 3.97 | 5.948 |
| 10,000 | 2.437 | 1.242 | 41.404 | 1.264 | 43.947 | 4.37 | 5.937 |

An unweighted linear fit to the six total times gives an estimated
1.54 s fixed cost plus 4.22 ms per state. The last interval added
4.20 ms/state for the groups alone. They accounted for 94.2% of the
10,000-state wall time, using 158.32 CPU seconds over 41.40 wall seconds.

All three 10,000-state measurements below used Rust packet SHA-256
`ff5e0df1261a519ed2ef27f8d6991d52303afc370e4964e072013a6a7dfb2eca`.
The serial module preparation and final join are included in every total.

| Decoder | Processes in group stage | Total s | CPU s | Aggregate GiB |
| --- | ---: | ---: | ---: | ---: |
| Specialized | 4 | 43.947 | 160.82 | 5.937 |
| Specialized | 3 | 50.947 | 136.57 | 4.406 |
| Original | 4 | 61.067 | 177.47 | 5.968 |

Holding the process count at four, specialization saved 17.12 s overall.
Separate diagnostic calls measured 16.599 s for the original decode and
0.145 s for the specialized one. The fourth worker saved 7.00 s relative
to three with the same specialization, costing 1.53 GiB of aggregate
peak and 24.25 additional CPU seconds. These comparisons use the same
machine and packet. They are single observations.

### Checks and driver boundary

All eight joins reported both audited endpoints with only
`propext`, `Classical.choice` and `Quot.sound`. Six fresh nonces and all
packet digests matched. Both decoders returned the same ordered rows and
rejected a count-preserving duplicate at every size. The constant-key
and nominal collision controls passed. The unchanged 100-state retained
row and four successor rejection controls took 0.616 s separately.
All 18 accounting tests and the hosted log scan passed.

The intended driver consumer is the closure case in
[RustSearch.validateRows](../../formal/experimental/f0029/RustSearch.lean).
Integration must bind the joined theorem to the exact loaded IR context
and packet rows there. It must also retain shape and distinctness evidence,
F0020 validation, source and core correspondence and safety, request
alignment, order eligibility and the sole `Run.verified` issuance gate.
This experiment replaces none of those checks. In particular the decoder
speedup does not discharge the separate shape proof.

## Driver integration CP1–4

### Where the proof enters the driver

The closure branch of [validateRows](../../formal/experimental/f0029/RustSearch.lean#L157)
consumes an equation for the executable `CertifiedRun.cover` check.
[Indexed.accepts](../../formal/experimental/scale/Chunks.lean) proves that
equation from the exact flattening, initial checks and every block. The
old `assemble` and `safety` conclusions follow through `cover_ok` and
`CertifiedRun.safe`.

[Bound](../../formal/experimental/scale/BoundRows.lean) requires the quoted
program to equal the executed program, the packet answer to equal the
closure of precisely those rows in order, and the executed program to
pass #608. Uniqueness of successful loading identifies the context with
`Inputs.ir`, the context used for F0020. The existing
[Kernel.validates](../../formal/experimental/f0029/RustSearchChunks.lean#L83)
then rewrites the original validator and extracts `RowEvidence` from its
success. That module is byte-identical to the one at `ee5f061bf` and
on the B0 branch at `cd26ecc94`. The driver still needs nonempty, distinct
and correctly counted rows, their exact source image, lossless construction
of the ordered tree, F0029 closure and independent source safety.

The [rows harness](../../ci/experimental/scale/shards.py) verifies the hash
of the installed `RustSearchKernel.lean` and stages its unchanged prefix
through `capture`. This preserves the installed `Components` statement,
quotation and candidate model. The planner and installed quotation decode
the same bytes separately. Only one search takes place. Both evaluations
are charged. Source and object digests are rechecked between phases, and
the original capture and the staged packet must still match at exit.
[Controls](../../formal/experimental/scale/driver/Attach.lean) change only
the state type or reverse the same rows with the same count. Both require
a proof that the original proposal cannot bind to the changed packet.

[Complete](../../formal/experimental/scale/driver/Complete.lean) requires
the exact `Components` of the packet, candidate and result. The probe leaves
the sealed installation untouched. It neither runs the installed provider's
ordinary monolithic proof and negative controls nor enters issuance.

### Hosted result and stopping point

[Preflight](https://github.com/vrai-lang/vrai/actions/runs/50724248333)
at `969eb0ded` passed the generic equation and loaded-context checks.
[Fresh run](https://github.com/vrai-lang/vrai/actions/runs/50725074703)
at `43ef7abf5` reused the reviewed row lemma and **failed at the 625-state
shape guard**. The 100-state invocation finished all the way through
`Kernel.Components` in 16.014 s at 2.873 GiB aggregate RSS. Neither size
is an issued receipt. The stock Lean 4.37.0 process and group monitor
retained the 7 GiB aggregate cap and 90 s invocation limit.

The four-vCPU Ubuntu 24.04 x64 host took 1,224.11 s for the cold installation
(297 Lean modules in 674.93 s included), 35.32 s for the Rust test harness
and 5.27 s for the probe modules. Separate Rust captures took 2.630 s and
2.626 s for the two measured sizes. The remaining four captures have no
driver measurements. The 21 accounting tests passed. The retained row and
four successor corruption controls passed separately in 0.669 s. Both
sizes rejected the crossed program and reordered packet. Completed proof
audits reported only the standard axioms.

The table gives seconds per process or group, including import time.
RSS in GiB sums the workers' individual high-water marks within each group,
excluding the monitor. The overall admission guard also counts the monitor.
Each invocation uses its own packet. The table omits interstage custody
and Python overhead, included in the completed total above.

| Stage | 100 states (s) | RSS (GiB) | 625 states (s) | RSS (GiB) |
|---|---:|---:|---:|---:|
| Proposal from packet | 0.462 | 1.290 | 0.513 | 1.297 |
| Indexed blocks (2 or 4 processes) | 1.445 | 2.846 | 4.570 | 5.951 |
| IR join, reachability and safety | 0.463 | 1.278 | 0.501 | 1.278 |
| Installed quotation and executable proposal | 0.914 | 1.368 | 1.729 | 1.391 |
| Packet binding and two rejection proofs | 0.450 | 1.279 | 0.460 | 1.286 |
| Inputs, F0020, slots and loaded cover | 1.187 | 1.406 | 1.178 | 1.406 |
| Source map and ordered tree equality | 1.073 | 1.400 | 13.412 | 4.693 |
| F0029 closure | 1.710 | 1.605 | 16.526 | 5.545 |
| Nonempty, distinct, correctly counted rows | 2.257 | 1.677 | stopped at 20.145 | 6.973 |
| Independent source closure | 5.553 | 1.494 | unrun | unrun |
| Components | 0.440 | 1.273 | unrun | unrun |

At 625 the IR portion took 5.584 s. Mapping and the core proof alone
took 29.938 s. The next command was the single conjunction in
[Shape](../../formal/experimental/scale/driver/Shape.lean). The monitor
killed it at 7,340,232 KiB against 7,340,032 KiB allowed. No later proof
ran. The duplicate scan is the leading suspect within that command
given its pairwise comparisons and the earlier isolated measurement.
The log gives no separate completion time for any conjunct. The earlier
decoder specialization does not imply a kernel proof of uniqueness.

### Reassessment before installed issuance

* First isolate the shape conjuncts. A proposed inverse from values to
  positions, checked at every row, would prove uniqueness even with
  untrusted keys. Preserve the original `Nodup` conclusion. Price source
  closure separately because it uses list membership for successors.
  Reuse an address only after checking the independent source value.
  Split the mapping and exact-tree costs before choosing a tree change.
* The installed [schedule](../../formal/experimental/f0029/RustSearchFront.lean#L130)
  requires six specific Lost Update methods. The integer ring has three
  different methods. The installed proof cannot establish its production
  premises without additional work. No ring-specific proof was added.
* The alternative to assess with the B0 owner is a 625-state Boolean model
  on the [shared provider](https://github.com/vrai-lang/vrai/blob/cd26ecc945029b9f5f5d86f511768581bd6c6051/formal/experimental/f0029/B0V1Packet.lean#L78).
  Three disjoint rotations of lengths 3, 13 and 16, each with one true
  bit, have period 624. A separate bit set once on the first step adds
  one transient state. This is a candidate input, with no tested cost
  or admission yet. B0 also requires ordinary acceptance, classification,
  production, alignment, receipt projection and source evidence. The
  existing `Run.verified`, #608 checks, seals, import and axiom audits
  must remain in force. Row validation alone cannot select a provider.

## Driver integration CP5

[Positions.nodup](../../formal/experimental/scale/Positions.lean) checks
a proposed inverse on every row in packet order. A function cannot return
two different positions for the same value. The theorem quantifies over
any such function and derives the original list's `Nodup`. No ordering,
uniqueness or completeness of the proposed index is assumed.

The proposer builds a balanced lookup tree with a bucket per comparison
class. Structural comparison within a bucket distinguishes nominal type
IDs that the IR order ignores. The expected work is one tree walk and
one bucket scan per row. A large comparison class can still take quadratic
work. The kernel checks the scan against the actual bound rows. Controls
cover a missing index, exchanged positions, a nonadjacent duplicate and
two distinct atoms with the same ordinal. The separate count and nonempty
proofs and the original conjunctive shape conclusion are all mandatory.

[Hosted rows run](https://github.com/vrai-lang/vrai/actions/runs/50728425487)
at `d2d7f5d04` used stock Lean 4.37.0 on Ubuntu 24.04 x64 with four
Xeon Platinum 8573C CPUs. Installation took 1,141.14 s, harness compilation
34.11 s, and the two Rust captures 2.361 and 2.355 s. All 22 accounting
tests, four successor controls and both packet binding controls passed.
Only standard axioms appeared in the completed reports.

| Stage | 100 states (s) | RSS (GiB) | 625 states (s) | RSS (GiB) |
|---|---:|---:|---:|---:|
| IR proof including proposal and join | 2.254 | 2.857 | 5.332 | 5.912 |
| Quotation, binding and inputs | 2.385 | 1.407 | 3.067 | 1.408 |
| Nonempty and count | 0.416 | 1.274 | 0.437 | 1.283 |
| Inverse, uniqueness and shape | 0.730 | 1.335 | 3.038 | 1.755 |
| Source mapping and ordered tree | 1.041 | 1.401 | 13.677 | 4.693 |
| F0029 closure | 1.663 | 1.604 | 16.770 | 5.545 |
| Independent source | 5.425 | 1.494 | stopped at 47.648 | 1.903 |
| Final Components assembly | 0.430 | 1.274 | unrun | unrun |

Stage RSS is the maximum worker-group sum within that stage. Totals
include the monitor and custody overhead. The 100-state proof completed
in 14.400 s at 2.884 GiB. At 625, row shape now finished in 3.475 s.
The source proof was still running when the 90 s shared deadline fired
(90.053 s including teardown, 5.939 GiB peak, exit 124). No 625-state
`Components` proof or receipt resulted. These are fresh hosts and packets,
so elapsed differences from CP4 are not paired speedups.

### Source in isolation

[Hosted source-only run](https://github.com/vrai-lang/vrai/actions/runs/50731336294)
at `3a32f2795` used another cold installation (880.19 s) and new captures.
[SourceOnly](../../ci/experimental/scale/SourceOnly.lean) checks #608, the
closure answer and the exact source image before using the same
`SourceSem.Chunks.finish`, width planner with budget 112, and `scanAll`.
It imports no prior attempt and emits no proof object. The two measured
packet digests in each run matched that run's captures and all four differed.

* 100 states passed in 4.553 s, 1.531 GiB aggregate. The marked source
  proof took 3.971 s.
* 625 states hit the 90 s diagnostic limit after entering source checking,
  with 90.046 s including setup and teardown, 2.230 GiB aggregate,
  exit 124. There is no completion time for the proof.

The source stage alone exhausted the time budget. Cost inside it is still
unattributed. [closedSafe](../../formal/experimental/semantics/SemCheck.lean#L14)
checks list membership for every successor. For a permutation of a cycle
with one edge to each of 625 positions, linear scans visit 195,625 list
entries before counting initialization. A useful next comparison is to
check addresses against the actual source values, prove membership in
the original ordered list, and retain the original successor enumeration
and diagnosis. An IR edge hint alone cannot prove a source transition.
No provider, installation target, guard, trust assumption or issuance
policy changed.

## Driver integration CP6

### Independent source closure

[SourceIndex](../../formal/experimental/scale/SourceIndex.lean) takes
address hints for the successors of each **source** row. Each hint names
a block and an offset within it. The kernel compares the complete list
of lookup results with the complete list of source successors wrapped
in `some`. An invalid address returns `none`. Structural equality checks
the values, including nominal type and field names. Nothing requires
the source and IR to enumerate successors in the same order.

[SourceSeed](../../formal/experimental/scale/driver/SourceSeed.lean)
proposes blocks of 32 from the packet's mapped source values. The kernel
checks that flattening them gives exactly the original ordered source
image. The original initial-state inclusion check still runs on that
image. Two stock Lean processes split the blocks by parity. Each proof
checks the result of `SourceSem.load`, `successors` and `diagnose` on
its part, with access to the entire table. The join requires every
block through the actual end of the table. The proof recovers the
original `SourceSem.Chunks.checkAt` for each row and uses
`SourceSem.Chunks.finish` to prove `SourceSem.checkSafe` on the packet
graph, selection and rows. The existing `Kernel.validates` consumes
that equation unchanged.

The planner uses executable linear search for each address. Its cost
can still be quadratic. This experiment moves the kernel's repeated
membership work to two bounded list lookups per edge, with up to one
block-list traversal and one within-block traversal. It makes no
constant-time claim. The preflight [row bridge run](https://github.com/vrai-lang/vrai/actions/runs/50733917246)
at `a3009e400` passed with standard axioms only.

### Results and reassessment

[Hosted rows run](https://github.com/vrai-lang/vrai/actions/runs/50735025996)
at `b87e5cbab` completed **both generic Components proofs** under the
same 90 s and 7 GiB aggregate guards. It used the `rows` recipe in
[the benchmark justfile](../../ci/experimental/scale/justfile) on
Ubuntu 24.04 x64, four Intel Xeon 6975P-C CPUs, stock Lean 4.37.0
and Rust 1.97.1. The cold installation took 855.94 s including 460.009 s
for 297 shared Lean modules. Harness compilation took 26.31 s, probe
setup 4.65 s. Fresh Rust captures took 1.947 and 1.944 s respectively.
The captured packet digests beginning `3c0dc994a695` and `8a13a13b0b1d`
matched the corresponding verification inputs. The other four sizes
were captured only.

| Verification stage | 100 states (s) | RSS (GiB) | 625 states (s) | RSS (GiB) |
|---|---:|---:|---:|---:|
| IR packet, groups and join | 1.715 | 2.825 | 3.932 | 5.938 |
| Quotation, binding and loaded inputs | 1.835 | 1.407 | 2.315 | 1.408 |
| Nonempty and count | 0.337 | 1.274 | 0.347 | 1.283 |
| Inverse, uniqueness and shape | 0.550 | 1.335 | 2.246 | 1.755 |
| Source mapping and ordered tree | 0.744 | 1.401 | 11.404 | 4.693 |
| F0029 closure | 1.242 | 1.604 | 14.190 | 5.543 |
| Source proposal, equality, starts and controls | 0.540 | 1.326 | 1.244 | 1.459 |
| Source blocks | 1.287 | 2.904 | 4.982 | 2.899 |
| Source join and independent verdict | 0.664 | 1.275 | 0.684 | 1.278 |
| Components assembly | 0.337 | 1.274 | 0.346 | 1.281 |
| **Whole invocation** | **9.313** | **2.931** | **41.786** | **5.965** |

Each stage reports wall time and the largest sum of sibling peak RSS
within it. The whole invocation includes custody, process overhead and
the monitor. At 625 states, row shape took 2.593 s and independent
source checking took 6.909 s across 20 blocks including setup and join.
Mapping and translated closure together took 25.594 s, 61% of the
invocation. The IR workers still set peak memory. These hosts and fresh
packets differ from CP5, so the results establish feasibility without
isolating a speedup attributable to any single change.

All 23 accounting tests passed. The four IR corruption controls ran
separately at 100 states in 0.505 s. Both sizes passed the program and
order substitution controls and four synthetic source address controls
(nominal substitution, missing occurrence, bad offset and extra target).
The audits reported only standard axioms. The final proof uses the
unchanged `Components`, `RowEvidence`, #608 eligibility and executed IR
binding. There is no installed issuance here. Testing a frozen B0
installation with the Boolean rotation model remains a separate gate.

## Driver integration CP7

The [rotation fixture](../../ci/experimental/scale/rotation.spock) has
three disjoint one-hot Boolean rings of lengths 3, 13 and 16. They return
to their joint starting configuration after 624 steps. A separate
`started` bit is false initially and true after every transition. This
gives one transient state and a cycle of length 624. The invariant forbids
adjacent true bits at positions zero and one of the first ring. The
[capture test](../../spock/crates/spock/src/certified_strict/search/packet/tests/rotation.rs)
compares all 625 actual Rust rows with that sequence in order and checks
the staged packet twice around #608 eligibility and frozen-input revalidation.
The mathematical period is a fixture check and contributes no Lean premise.

The workflow checks out B0 at `cd26ecc945029b9f5f5d86f511768581bd6c6051`
separately. Its own source-profile installer builds a sealed CLI from a
clean archive. The test collector is added to a disposable Rust test target
after that build. [The probe](../../ci/experimental/scale/rotation.py)
uses the installed modules and a private proof directory. The new modules
are outside the installation seal. No probe can write a receipt through
the installed driver.

[SourcePacket](../../formal/experimental/scale/b0/SourcePacket.lean)
assembles the frozen `CheckedPacket` for a closure using the generic
`Bound.validated` result. It consumes the same ordinary acceptance proof,
checks the classified reading, layout, slot and request inventory, identifies
the production result by uniqueness and proves that projecting the original
answer gives the exact checked source rows. `B0.V1.certify` consumes the
original `sourceOK` equation. The final proof uses the installed
`RustSearchVerify` and `B0V1Audit` files verbatim. The probe checks their
compiled dependencies, axiom reports, contract and exact response bytes.
It never substitutes an IR-only verdict for this result.

### Where the full rotation stops

The [first run](https://github.com/vrai-lang/vrai/actions/runs/50737740446)
at `f56ce2471` built the installation in 1,043 s and captured the
625-state packet in 2.248 s. The original `B0V1Select` exceeded 90 s
before choosing a provider. The [phase diagnostic](https://github.com/vrai-lang/vrai/actions/runs/50740679865)
at `75796769f` took 0.0035 s parsing and 0.1683 s decoding the fresh
packet. It passed the order check and entered `B0.V1.route`, where it
remained until the deadline. This precedes `validateRows`. The two-state
control in that run reached assembly but resolved `layout` to the wrong
declaration. Qualifying the proof name fixes that elaboration error.

[Cold run at ba19f9230](https://github.com/vrai-lang/vrai/actions/runs/50743721932)
built the unmodified B0 installation in 961 s (558.23 s shared Lean),
the harness in 26.70 s and the private library in 4.876 s. Rust captured
the rotation in 2.341 s and `b0_safe` in 2.195 s. Each measurement below
had a fresh proof directory, one 90 s budget and one aggregate 7 GiB
guard. The rotation diagnostic and IR proof used identical packet bytes
(`21c1817a585c` prefix), with no object reuse between them.

| Input and endpoint | Wall (s) | Peak (GiB) | Result |
|---|---:|---:|---|
| 625, [selection phases](../../ci/experimental/scale/SelectionCosts.lean) | 90.035 | 1.311 | Deadline inside `B0.costs` |
| 2, frozen `b0_safe` through `Run.verified` | 20.594 | 1.678 | Passed with standard axioms, no claim written |
| 625, isolated `CoverOK` and `CertifiedRun.safe` | 14.570 | 3.003 | Passed with standard axioms, IR only |

The full job exited 124. The two-state audit traversed 20,749 constants
and 2,420 imports with zero banned entries. All 276 expected project
modules matched. The IR-only run checked 40 blocks across two processes,
including the final one-row block. It cannot select a provider or prove
the B0 contract.

### Isolating the field lookup

Declarations, tabulation, action expressions, the full program and
recording keys all completed in the selection diagnostic. The last marker
before timeout was the start of `B0.costs`, before `B0.enforce`. The cost
function reads `p.next i` for every field. The pinned Lean 4.37.0
implementation of `Fin.cases` in `Init/Data/Fin/Lemmas.lean` uses
`Fin.induction` with an unused recursive argument. Strict evaluation
visits earlier indices too. Nesting those functions in `B0.tabulate`
repeats the work for each suffix of the field list.

[Column](../../formal/experimental/scale/b0/Column.lean) keeps
`Fin.cases` as the logical definition and proves equality with a direct
zero-or-successor match for every type, length, head, tail and index.
The compiler simplification applies only to this wrapper.
[The experimental builder](../../ci/experimental/scale/column_build.py)
checks the frozen reader and installer hashes before editing a disposable
archive. It pins the extended base and source profile separately. The
staged module comparison against the original changes only `B0Source`.
The original tabulation correctness proof, charge schedule, route,
receipt statement and verification gate stay intact.

### Rerun with the proved executable lookup

[Hosted run at 7d166451e](https://github.com/vrai-lang/vrai/actions/runs/50746757538)
used the extended source profile `058c9acd3ae5`. The fresh install took
1,012 s including 612.15 s for the shared Lean build. Test harness
compilation took 26.39 s and the proof support library took 4.994 s.
The 28 harness tests and both Rust capture assertions passed. The
column equality reported only `propext` and `Quot.sound`. The separate
diagnostic completed in 2.259 s, including 0.186 ms between the costs
and enforcement markers. The following measurements start over with
the original selector and the exact corresponding capture.

* `b0_safe` (two rows, packet `f00a2748ce06`) took 2.187 s to capture.
  Its complete proof and audit passed in 21.936 s at 1.673 GiB aggregate.
  `Run.verified` used only standard axioms. The audit covered 276 project
  modules, 20,750 constants and 2,420 imports, with zero banned entries.
  Crossed program and reversed row controls and all four source address
  controls passed.
* `rotation` (625 rows, packet `e0d2db7e77b5`) took 2.335 s to capture.
  B0 proposed a closure of 625 entries. Ordinary checker acceptance,
  IR closure, crossed-program and reversed-row controls, lowering, layout,
  request agreement, row shape, source mapping and the ordered tree
  equality all passed. **The job failed at the aggregate memory guard**
  during the F0029 closure. No 625-state independent source proof,
  assembly, verification gate or audit ran. Neither model issued a receipt.

| Rotation stage | Wall (s) | Worker peak (GiB) |
|---|---:|---:|
| Frozen B0 selector | 2.178 | 1.304 |
| Wire quotation and ordinary checker proof | 20.931 | 2.008 |
| IR seed, two workers and join | 15.945 | 2.981 |
| Packet and executed IR binding | 0.377 | 1.286 |
| Loaded inputs, reading, layout and inventory | 11.725 | 2.182 |
| Row count and uniqueness | 3.907 | 1.965 |
| Source mapping and ordered tree | 17.235 | 5.600 |
| Translated closure, stopped | 14.841 | 6.977 |

The stop occurred at **87.494 s**, including custody and process
overhead. The last worker reached 7,315,968 KiB. With the monitor
the total was 7,341,404 KiB against the unchanged 7,340,032 KiB limit.
The 90 s clock also had under three seconds left.

For CP8 the first split is at the original `Finite.accepts` closure
equation, which is `checkTree`. Use the existing
[checkList and checkParts](../../formal/experimental/f0029/CertificateChunks.lean)
on one shared tree. To avoid rebuilding the right-nested values and
sorting them for each part, quote a proposed tree and prove its equality
to the required tree once. A proposed tree or permutation alone cannot
replace the ordered-tree equation. The time budget also needs attention.
The independent IR work can overlap ordinary acceptance after selection
under the aggregate guard. The two must still join on the same packet.
A sealed, installed implementation would need to cover all proof modules,
the extended import plan, the scheduler and the issue-time audits. The
private probe demonstrates none of that custody for its extra modules.

## Driver integration CP8

The hosted `issue` recipe builds from an archive of
`cd26ecc945029b9f5f5d86f511768581bd6c6051`. Only the archive gets the
proved executable column lookup, the scale proof provider and one Rust
telemetry line forwarding the checker's stderr. The frozen B0 branch,
reviewed statement and activation policy stay unchanged. The installer
checks the original source profile with the column substitution, then
checks a separate pin covering the extra shared Lean modules, the static
proof inputs, generator, scheduler, checker and import plan before and
after compilation. The usual file manifest and embedded CLI seal bind
the installation. Only the fresh Rust packet supplies model and row data.

[The provider](../../ci/experimental/scale/issue.py) admits B0 source
closures with at least two rows. The reverse-order corruption check in
`Attach` needs two distinct endpoints. Recording, singleton covers and
replay have no provider here. Selection, quotation, the executable
proposal, the loaded IR check and the #608 restrictions still apply.
The ordinary B0 proof prefix is taken from the pinned kernel module.
The old whole-packet proof body and the recording dispatch are absent
from this provider. A failed stage cannot invoke them.

* IR blocks have up to 16 rows and prove the original executable cover
  result. The proof binds the program and row order to the packet.
* [CorePlan](../../formal/experimental/scale/b0/CorePlan.lean) quotes
  candidate core values and a model. The kernel requires equality to
  the ordered projection and to the produced model. It checks the tree
  round trip and global obligations, and checks up to 32 rows per
  `Certificate.block` against the entire tree. `checkParts` assembles
  the blocks. The remaining suffix must be empty.
* Independent source blocks have up to 32 rows. The planner times
  successor computation and address lookup separately. The probe count
  is implied by first-match indices, including a full traversal for a
  miss. Kernel checks still require matching values for every successor.

The original `RustSearchVerify` and `B0V1Audit` are unchanged. The latter
walks the compiled constants used by `Run.verified`, including theorem
bodies. Before writing a claim the checker requires every expected
`part`, `corePart` and `sourcePart` in that walk, each owned by its exact
worker module, plus each join and the issuing proof. Loading an unused
module cannot satisfy this test. The gate also checks the compiled
imports, axioms, exact contract, proposal bytes, final packet digest,
invocation, installed tools and strict outcome.

### First installed attempt

[The probe at af8e8e0e3](https://github.com/vrai-lang/vrai/actions/runs/50750452288)
verified the two-row control. The 625-row rotation stopped at 29.686 s
when mapping, row count and core planning jointly reached 7,342,116 KiB
including the monitor. [The first installation at afe7ab67a](https://github.com/vrai-lang/vrai/actions/runs/50751189362)
reproduced the stop at 33.954 s and 7,340,968 KiB on a fresh packet
`52c3403fc7c5`. The CLI returned 150 with no evidence or claim.
Installation took 963 s, including 575.098 s compiling 404 shared modules.

On that installation the two-row `b0_safe` control **issued** under
`vrai.b0-source/1`, packet `0c502d8ece1e`. The CLI took 21.897 s,
including 20.181 s and 4,360,976 KiB for verification. The audit observed
280 project modules and the required three chunk proofs. Separate
substitutions in copies of the installation changed `CoreBind.lean`,
`SourceIndex.olean` and `issue.py`. Each produced the corresponding
file-specific refusal before search, no claim and exit 150. Neither a
damaged installation nor the guard stop produced a violation.

The integer ring ran separately. The original `rows` benchmark proved
`Components` in 12.441 s at 100 rows and 52.985 s at 625. Address lookup
grew from 2.587 ms (5,050 probes) to 96.665 ms (195,625 probes). Proposal
successor evaluation grew from 1.876 ms to 11.239 ms. Lookup is quadratic
on these covers but occupied less than 0.2% of the 625-state verification.
These are measurements of the planner, excluding the independent kernel
proof of the proposed addresses.

### Isolating core reconstruction and timing the integer baseline

[Run 50753934198](https://github.com/vrai-lang/vrai/actions/runs/50753934198)
at `227fb815e` moved the core proposal out of the mapping batch. The
proposal now contains a tree. The kernel checks
`Tree.ofList table.toList = table` and `table.toList = data` separately.
Thus the workers see a literal tree and the validator still sees exactly
`Tree.ofList data`. Tree construction and the order proof took 4.629 s
and 4.120 s. All rotation chunk proofs and `Kernel.established` passed.
The deadline stopped `RustSearchVerify` after 2.419 s of its own work.
Total verification including teardown took 90.065 s with a 5.946 GiB
aggregate peak. The 91.612 s CLI invocation returned exit 150 on packet
`df3329ccfd75` with no evidence or claim. Installation took 877 s.
This was the first stop on time after removing the memory bottleneck.

**Integer ring, separate runner.** In that run `rows` again proved the
original generic `Components` on 100 and 625 rows. The benchmark keeps
the integer expression, single field, original core closure check and
four IR workers. It does not exercise B0 or issue. Installation took
1,209.46 s plus 36.45 s for the capture harness. The original capture
suite also collects larger packets. Only 100 and 625 went to the
verifier. The 625-row packet `bb60cc08aee2` took 2.443 s to capture and
55.727 s to verify, with a 5.998 GiB aggregate verification peak.
The following stage peaks sum the high-water marks of sibling workers.
The aggregate peak additionally includes the Python monitor. Stage
times exclude some custody and process overhead.

| Integer ring, 625 rows | Wall (s) | Worker peak (GiB) |
|---|---:|---:|
| IR seed, groups and join | 5.563 | 5.971 |
| Wire quotation | 1.607 | 1.391 |
| Packet binding | 0.479 | 1.286 |
| Loaded inputs | 1.184 | 1.406 |
| Count and uniqueness | 3.735 | 1.755 |
| Mapping and ordered tree | 14.597 | 4.693 |
| Translated closure | 17.926 | 5.545 |
| Source proposal and initial checks | 1.848 | 1.460 |
| Source workers | 7.289 | 2.949 |
| Source join and independent closure | 0.911 | 1.278 |
| Components | 0.469 | 1.281 |

Source successor evaluation and lookup took 11.622 ms and 99.621 ms
on the ring. On rotation they took 195.141 ms and 156.629 ms with
195,626 probes. Rotation's last successor is the second row. The
two source workers took 31.511 s together on rotation. The field
count, expressions and separate machines all differ, so the timing
difference does not isolate a cost per field.

### Concurrent core and source checks

Both attempts of the final hosted CP8 run used code revision
`3fbce70fd`. The subsequent commits `d7ea6d8cb` and `ea1816d43`
changed documentation only.

At that revision the core worker proves all 20 blocks separately in one
process alongside the two source workers. The two core equalities remain
in separate modules. Core planning now overlaps the source proposal and
uniqueness, while the order check runs alone. The scheduler permits at
most three concurrent workers and keeps a single 90 s deadline and a
7 GiB aggregate limit. Each worker has its own output and an outstanding
worker is killed and reaped on failure. The seal covers source profile
`bae2c1c6caba46c0e5c4e213d2a319ecf1fb87cc6f09c2bdb8fb254e5428c0a0`.

[Attempt 1](https://github.com/vrai-lang/vrai/actions/runs/50756852306/attempts/1)
on a four-vCPU Intel Xeon Platinum 8573C took 1,302 s to install,
including 776.603 s compiling 404 shared Lean modules. The control
issued in 29.204 s, with 27.076 s in verification. All three damaged
copies were rejected. Rotation reached the shared deadline during the
concurrent core and source checks. Packet `579a969b852f` took 90.103 s
including teardown and 6.330 GiB. The CLI took 92.533 s and returned
150 without a claim. The ordinary proof took 33.620 s compared to
21.633 s on the earlier AMD EPYC 9V45 runner. This prompted one repeat
at the identical revision with fresh installation, search and packet.

| Boolean rotation, attempt 1 | Wall (s) | Worker peak (GiB) |
|---|---:|---:|
| Selection | 2.895 | 1.302 |
| IR seed | 0.608 | 1.288 |
| Ordinary proof and IR workers | 33.620 | 5.022 |
| IR join and packet binding | 0.989 | 1.285 |
| Loaded inputs, mapping and count | 14.740 | 5.348 |
| Source proposal, shape and core plan | 10.285 | 5.263 |
| Core order | 5.906 | 2.445 |
| Core and source workers, interrupted | 20.748 | 6.219 |

The IR workers finished in 23.299 s and 25.661 s inside the ordinary
proof batch. Mapping took 3.397 s, count 0.638 s, shape 4.878 s and the
source proposal module 7.414 s. Planner successor evaluation took
436.685 ms and address lookup 421.285 ms for 195,626 probes. No join
of the core or source checks or later stage completed on this packet.

[Attempt 2](https://github.com/vrai-lang/vrai/actions/runs/50756852306/attempts/2)
on a four-vCPU AMD EPYC 9V74 took 1,043 s to install, including 639.217 s
compiling the shared modules. It also reached the deadline. The fresh
rotation packet `900b03c0785a` took 90.098 s with a 6.295 GiB aggregate
verification peak. The CLI took 91.923 s and returned 150 without a
claim. The core worker finished. Neither source worker completed by the
deadline. Neither final attempt reached the downstream joins, assembly,
verification or audit for rotation. The gate stayed red on both runs.

| Boolean rotation, attempt 2 | Wall (s) | Worker peak (GiB) |
|---|---:|---:|
| Selection | 2.808 | 1.302 |
| IR seed | 0.608 | 1.288 |
| Ordinary proof and IR workers | 28.365 | 5.015 |
| IR join and packet binding | 0.976 | 1.286 |
| Loaded inputs, mapping and count | 11.810 | 5.271 |
| Source proposal, shape and core plan | 8.250 | 5.292 |
| Core order | 4.908 | 2.445 |
| Core and source workers, interrupted | 32.136 | 6.185 |

The IR workers took 17.395 s and 19.125 s. Mapping took 2.921 s, count
0.556 s, shape 4.993 s and the source proposal module 5.872 s. Of that
module, computing successors took 273.850 ms and finding the 625
addresses took 239.393 ms. The core worker took 20.788 s. Time in the
last batch is a lower bound on the concurrent work needed.

### CP8 reassessment

**Only the control issued.** The repeat control packet `2d60c0168b2d`
issued in 24.590 s including 22.920 s of verification. Each final
attempt passed 31 accounting tests, the pre-search substitutions and
the compiled dependency, import and axiom checks for this receipt.
The compiled control proof used all three required blocks. Its audit
reported 20,825 constants and 2,424 imports, none banned, with 280
project modules. Only the standard axioms were reported. There is no
625-state receipt, even though the earlier packet at `227fb815e` reached
`Kernel.established`. Proof results from different packets cannot be
pooled. No aggregate limit was raised, model-specific proof introduced
or B0 capability activated.

For the next decision, prioritize source worker time and how late the
workers start. On the repeat, verification spent about 58 s before
starting those checks, including 28.365 s on the critical path through
the ordinary proof. Even eliminating all address lookup would save
less than 0.3 s there. One bounded test would separate packet quotation
from ordinary acceptance. The source table needs the exact packet and
mapped rows. It can be prepared before ordinary acceptance and the IR
join finish. Schedule the independent checks as soon as those inputs
are available, charging all concurrent work to the same guard. Require
the same joins, ordinary proof and final audit before issuing. Measure
the gain on rotation before attempting a larger installed packet.

## Driver integration CP9

At `4c151b961`, `Wire` quotes the packet. `Ordinary` imports that
quotation and proves the ordinary checker obligations from the pinned
B0 kernel. The mapping proof needs only the packet and decoded rows.
It can now start before ordinary acceptance and the IR join. The
independent source workers check the mapped rows against the packet's
original graph and selected model. A completed source worker alone
cannot establish packet identity, acceptance or a verdict.

The scheduler runs at most three single-threaded Lean workers. It
checks the staged inputs before each launch and waits for each imported
module to finish and pass its audit. The first lane runs ordinary
acceptance then the second source worker. The second lane runs mapping,
source planning, the first source worker and the loaded input check.
The third lane checks the IR chunks, binds them to the packet and checks
the core chunks. All three lanes share the same 90 s and 7 GiB budget.
The memory check sums lane high-water marks, including finished workers,
and charges the monitor. A failed worker stops the batch.

`Kernel.established` still requires the original ordinary proof, exact
IR and ordered row binding, loaded inputs, shape, mapping, translated
closure and independent closure. The compiled dependency audit now
also requires `Kernel.proposedPacket` from `Wire` and `Kernel.checked`
from `Ordinary` in `Run.verified`. The tested installation uses source
profile `7438182191d8afa78cb15dac8e6c6f82795a7b3987ef3083bc36df5bb9df9c55`.
Frozen B0 at `cd26ecc94`, its reviewed statement, the #608 check and
the stock kernel are unchanged. No model-specific proof was added.

### Integer ring

The [rows runner](https://github.com/vrai-lang/vrai/actions/runs/50764997182/job/156653423540)
used an Intel Xeon 6975P-C. Cold installation took 861.58 s, shared
probe setup 4.81 s and the harness build 25.95 s. The capture harness
still writes all six sizes. Only 100 and 625 entered verification.
Both proved `Components`, with no issuance. The 100-state check took
10.074 s and 2.929 GiB. The 625-state packet `3ef11fa2d2a4` took 1.962 s
to capture and 44.311 s to verify at 5.966 GiB including the monitor.
The source planner spent 8.858 ms evaluating successors and 73.356 ms
on address lookup (195,625 probes). The longest two stages were the
translated closure and the ordered mapping. The ring uses four IR
workers and a single translated closure check.

| Integer ring, 625 rows | Wall (s) | Worker peak (GiB) |
|---|---:|---:|
| IR seed, groups and join | 4.132 | 5.938 |
| Wire quotation | 1.195 | 1.391 |
| Packet input and binding | 0.715 | 1.286 |
| Loaded inputs | 0.857 | 1.408 |
| Count and uniqueness | 2.762 | 1.755 |
| Mapping and ordered tree | 11.844 | 4.693 |
| Translated closure | 14.963 | 5.545 |
| Source proposal and initial checks | 1.393 | 1.464 |
| Source workers | 5.251 | 2.883 |
| Source join and independent closure | 0.716 | 1.278 |
| Components | 0.379 | 1.281 |

### Installed Boolean rotation

**The [installed job](https://github.com/vrai-lang/vrai/actions/runs/50764997182/job/156653423981)
issued a 625-state receipt through `Run.verified`.** The CLI returned 0
in 91.527 s. The guarded verification within it took 89.674 s and
6.317 GiB including teardown and the monitor. The margin was just
0.326 s. The isolated installation took 953 s on an Intel Xeon 6975P-C,
including 556.464 s rebuilding 404 shared modules. The control
`b0_safe` issued in 20.565 s, including 18.806 s of verification at
4.479 GiB.

The installed `vrai.b0-source/1` claim, custody record, eligible order
check and verification costs were checked against the same packet
`90807d8bb8111f7fb3b63992c24277f44f35c56bb7798cb2b814b673d6452693`
and invocation
`ca0772246f5cd35d72eb065239ae00c2c75cb379d158e642075c428e95095c49`.
The audit verified 284 project modules, 20,976 constants and 2,428
imports, with no banned dependencies. The proof consumed all 40 IR,
20 core and 20 source chunks. There was no monolithic fallback.
`Run.verified` reported only `propext`, `Classical.choice` and
`Quot.sound`. Both hosted jobs passed all 32 accounting tests. Separate
substitutions of `CoreBind.lean`, `SourceIndex.olean` and `issue.py`
each caused exit 150 before search, without a claim or evidence.

Worker start times are relative to the verification clock. Overlapping
durations cannot be added. The three-lane batch from ordinary acceptance
through the last core chunk took 72.140 s, with a conservative sum of
lane peaks of 6.206 GiB before the monitor.

| Boolean rotation, 625 rows | Start (s) | Wall (s) | Worker peak (GiB) |
|---|---:|---:|---:|
| B0V1Select | 0.001 | 2.192 | 1.304 |
| Seed | 2.197 | 0.513 | 1.303 |
| Wire | 2.197 | 2.861 | 1.391 |
| PacketInput | 5.072 | 0.346 | 1.266 |
| Ordinary | 5.426 | 26.492 | 1.924 |
| Mapping | 5.433 | 2.729 | 1.860 |
| Group0 | 5.442 | 22.759 | 1.514 |
| SourceSeed | 8.170 | 4.879 | 1.894 |
| SourceGroup0 | 13.057 | 39.250 | 2.302 |
| Group1 | 28.209 | 21.340 | 1.498 |
| SourceGroup1 | 31.984 | 44.728 | 2.301 |
| Join | 49.592 | 0.619 | 1.272 |
| Attach | 50.249 | 0.540 | 1.281 |
| CorePlan | 50.826 | 10.061 | 1.427 |
| Loaded | 52.343 | 17.134 | 2.176 |
| CoreGroup0 | 60.928 | 16.630 | 1.602 |
| CoreBind | 77.595 | 5.228 | 2.443 |
| RowCount | 77.633 | 0.521 | 1.277 |
| CoreJoin | 77.677 | 0.590 | 1.297 |
| Shape | 78.193 | 3.898 | 1.960 |
| SourceJoin | 78.306 | 0.383 | 1.270 |
| Independent | 78.728 | 0.486 | 1.268 |
| Translated | 82.861 | 1.770 | 1.694 |
| B0V1Kernel | 84.668 | 0.379 | 1.285 |
| RustSearchVerify | 85.084 | 2.848 | 1.410 |
| B0V1Audit | 87.981 | 1.637 | 1.605 |

### CP9 reassessment

The first source worker started at 13.057 s, during ordinary acceptance.
The second started at 31.984 s, before the IR join. Both had waited
until about 58 s on the CP8 repeat. The planner spent 232.466 ms
evaluating successors and 199.038 ms finding their addresses in
195,626 probes. The two source workers took 39.250 and 44.728 s.
The slower one finished at 76.712 s, just before the core worker
finished at 77.558 s. Reducing address lookup alone would leave that
critical path intact. Both source evaluation in the kernel and the
serial IR and core work merit measurement at larger sizes.

This is one successful hosted run. The narrow deadline margin and host
variation at CP8 leave repeatability open. The 10,000-state installed
attempt awaits reassessment. The earlier 10,000-state IR proof measures
only one part of the installed obligation.

## Driver integration CP10

The [two trials](https://github.com/vrai-lang/vrai/actions/runs/50768478480)
at `40b9bac2f` use the CP9 verifier at `4c151b961` unchanged. Each
runner builds its own installation, exercises the two-state control
and three damaged copies, then runs the original Boolean rotation once.
The jobs run independently so a timeout on one cannot cancel the other.
The CP9 receipt is excluded from this pair. Each verification has a
single 90 s deadline and 7 GiB aggregate guard shared by every stage.
An issued receipt must carry the current invocation and packet digest,
match the exact tool identities and pass the compiled dependency audit
through `Run.verified`.

**Neither 625-state attempt issued.** Both hit the shared deadline.
The CLI returned 150 without a claim or evidence on each fresh packet.
The workflow stayed red. Both two-state controls issued, both jobs
passed 32 accounting tests and each rejected all three damaged copies
before search. The runner log scan passed. No trial was retried.

| Measurement | [Trial 1](https://github.com/vrai-lang/vrai/actions/runs/50768478480/job/156665004852) | [Trial 2](https://github.com/vrai-lang/vrai/actions/runs/50768478480/job/156665004453) |
|---|---:|---:|
| Four-vCPU runner | AMD EPYC 7763 | Intel Xeon 6973P-C |
| Rotation packet SHA-256 prefix | `1cffe905d9f8` | `00e5fffd2e9b` |
| Cold installation, s | 1,365 | 953 |
| Of which 404 shared modules, s | 826.928 | 560.953 |
| Two-state verification, s | 26.346 | 19.585 |
| Rotation CLI, s | 92.288 | 92.117 |
| Rotation verification including teardown, s | 90.088 | 90.054 |
| Three-lane batch wall, s | 81.498 interrupted | 74.766 |
| Three-lane batch CPU, s | 243.332 | 219.642 |
| Sum of lane high-water marks, GiB | 6.190 | 6.205 |
| Aggregate peak including monitor, GiB | 6.301 | 6.316 |

The two packet hashes differ from one another and from the CP9 success.
The aggregate peak is the conservative charge used by the guard. Lane
maxima can occur at different times. Neither trial reached 7 GiB.

### Critical path

Times below are seconds from the start of guarded verification.
The three lanes overlap. An interrupted interval gives only a lower
bound on the work needed. A blank stage never ran.

| Stage | Trial 1 | Trial 2 |
|---|---:|---:|
| Selection, seed, quotation and packet input | 0–8.598 | 0–5.372 |
| Ordinary acceptance | 8.598–38.230 | 5.372–33.257 |
| Second source worker | 38.304–90.087 interrupted | 33.325–77.020 |
| Mapping and source proposal | 8.606–22.003 | 5.380–15.148 |
| First source worker | 22.013–74.280 | 15.158–63.220 |
| Loaded inputs | 74.320–89.754 | 63.266–80.130 |
| IR chunks, join and binding | 8.617–62.348 | 5.388–49.057 |
| Core plan | 62.390–77.745 | 49.091–59.128 |
| Core chunks | 77.789–90.087 interrupted | 59.168–79.404 |
| Order, shape and joins in parallel | | 80.169–85.774 |
| Translated closure and packet assembly | | 85.774–88.062 |
| Issuing theorem | | 88.099–90.053 interrupted |
| Final compiled dependency audit | | |

**Trial 1** still had two active lanes at the stop. The second source
worker had run for 51.783 s and the core worker for 12.298 s. Neither
completed. The order, shape, joins and issuing checks remained. No
end-to-end time can be inferred by borrowing those stages from CP9.

**Trial 2** waited for the first source worker followed by loaded
inputs, 0.726 s behind the IR and core lane. Then `CoreBind` took
5.569 s, longer than the concurrent shape and join lanes.
`Kernel.established` passed. The verifier stopped `RustSearchVerify`
after 1.955 s. It never established `Run.verified` or ran the final
audit on that packet.

### CP10 reassessment

The three workers used 99.5% and 97.9% of their available CPU time
during the long concurrent batch. At fixed CPU work, perfect scheduling
within that batch could recover at most 0.388 s and 1.552 s respectively
(wall time minus CPU seconds divided by three). The source workers
alone consumed at least 104.050 s and 91.757 s of combined worker wall
time. The planner made 195,626 probes per trial, taking 560 ms and
191 ms for address lookup.

Prioritize reducing kernel work per row on the existing 625-state
input. The first experiment should separate successor evaluation,
target equality and diagnosis in `SourceIndex.checked`. Both
`successors` and `diagnose` inspect `step`. Measure how much reduction
they share before attempting a generic lemma that derives both from
one checked step. The IR and core lane also took 74.016 s in trial 2,
so speeding up only the source workers leaves a comparable critical
path. Keep the ordinary proof, final audit and full receipt gate in
the next measurement. No intermediate or 10,000-state installed run
was attempted.

## Driver integration CP11

### What the kernel spends time on

**Interpreting the source action dominates.** In the
[hosted `row-costs` probe](https://github.com/vrai-lang/vrai/actions/runs/50778173731/job/156697483116)
at `15ad5ebeb`, the complete source check took 125–128 ms per row.
The IR check took about 40 ms and the sorted core check took 22–26 ms.
Both `successors` and `diagnose` inspect `step`, yet the combined
reduction cost was close to either path alone. The measurements give
no basis for expecting a second step's worth of savings from manually
sharing the call.

The probe used the original evaluator and a fresh 625-state capture
`543bd2d830cdf926ff079185f04e8f231818a1be851da0635ee976c230afd1cd`.
On an Intel Xeon 6975P-C the separate installation took 915 s
plus 4.924 s for the probe support modules.
The guarded diagnostic ran for 32.818 s at 4.889 GiB, including packet
setup. It could not issue. Each number below is elapsed milliseconds
per row between synchronous Lean commands around a separate
`decide +kernel` declaration for 16 rows. Each table uses its own
ordering. Times include slice setup and competing workers. The probes
overlap in what they reduce, so differences close to the timing noise
should not be interpreted as negative costs.

| Obligation | Offset 32 | Offset 544 |
|---|---:|---:|
| Source load and slice | 33.90 | 20.88 |
| Source field lookup, all fields | 66.53 | 40.48 |
| Source step, no fault | 133.22 | 109.68 |
| Source predicates | 28.01 | 24.47 |
| Source diagnosis | 128.13 | 116.53 |
| Source successor targets | 118.16 | 115.21 |
| Source complete | 128.31 | 125.33 |
| IR load and slice | 0.56 | 0.49 |
| IR state checks | 10.43 | 7.33 |
| IR successors | 47.37 | 32.24 |
| IR local checks | 61.06 | 44.56 |
| IR successor targets | 38.72 | 33.89 |
| IR complete | 40.58 | 40.15 |
| Core slice | 1.10 | 5.51 |
| Core successor fault flag | 14.27 | 18.78 |
| Core successor targets | 21.07 | 25.92 |
| Core complete | 22.25 | 25.97 |

### Reusing the source proof

The isolated builder projects the source-only parts of the pinned B0
proofs into `ScaleAgreement`. The original aggregate import would pull
in legacy translation. The new module recompiles the source derivation,
including `source_agrees` and `diagnose_iff`, against the permitted
imports. The original source pins, the aggregate projection pin and the
compiled import audit all apply. Frozen B0 remains at `cd26ecc94`.

For every admitted B0 reading, the existing theorem specifies source
loading, the exact singleton successor with no fault, and the ordered
predicate results for any encoded Boolean state. `ColumnPlan` quotes just
the columns and expressions and proves equality to the projection of
the reading selected on the captured packet. The kernel checks that
each input round trips to the identical nominal record, checks the
successor at the supplied address and checks every observation.
`SourceColumns.piece` derives the original `SourceIndex.piece`, so
initialization, the ordered mapping, full block coverage and
`SourceSem.checkSafe` still have their original statements. The source
planner still evaluates the original semantics to suggest addresses.
Its output has no authority to establish membership.

CP10 trial 2 spent 74.016 s on a single lane from the first IR chunk
through the last core chunk. That included 42.514 s in the two IR
workers, 10.037 s in core planning and 20.236 s in the core worker.
With less source work to schedule, run the two IR stripes concurrently
with ordinary acceptance and split core blocks between two lanes after
the join. The same three-lane cap, shared deadline, aggregate RSS
guard and final gate apply. The compiled dependency walk from
`Run.verified` now also requires the exact column equality, the generic
block lemma and both B0 theorems under their expected module owners.

### Two cold installed trials

**Both independent installations issued a fresh 625-state receipt.**
The [first attempt](https://github.com/vrai-lang/vrai/actions/runs/50778952821/attempts/1)
used `dbf5c6588` and the `issue` recipe on Ubuntu 24.04 x64. The
aggregate pin was
`f3f853e1dd06a57ade0fd37d15e285303a6a991824ca31a88f30559103fad0f4`.
Each trial rebuilt 406 modules. Installation time includes those
modules and the Rust binaries. The CLI time includes a fresh search
and guarded verification. Peak is the conservative sum of concurrent
lane high-water marks plus the monitor.

| Measure | [Trial 1](https://github.com/vrai-lang/vrai/actions/runs/50778952821/job/156700114576) | [Trial 2](https://github.com/vrai-lang/vrai/actions/runs/50778952821/job/156700115090) |
|---|---:|---:|
| Intel Xeon | Platinum 8573C | 6973P-C |
| Installation (s) | 1,219 | 1,034 |
| Shared modules (s) | 723.217 | 613.108 |
| Two-state control verification (s) | 23.009 | 20.122 |
| Rotation CLI (s) | 87.213 | 77.436 |
| Rotation verification (s) | 85.005 | 75.430 |
| Margin under 90 s (s) | 4.995 | 14.570 |
| Aggregate verification peak (GiB) | 6.096 | 6.107 |
| Main three-lane batch (wall s) | 64.247 | 57.158 |
| Main three-lane batch (CPU s) | 181.217 | 148.006 |
| Source address lookup, 195,626 probes (s) | 0.388 | 0.305 |

Trial 1 bound packet
`b993a37d0476ca48d5a910dab1a994f01f31c599809b8a60ffcfba682dcd8129`
to invocation
`5df2fca9372f06e22f39a5216acf677ccc495430d6d4b621e535f0122386a916`.
Trial 2 bound packet
`303e17e51052390670bab7b27d9cd36d45918fec61c6b696708e4047e37562a1`
to invocation
`e5cb16f8dd5912ab971412188e39963378c926607c8d1f6d0631c1c240732d70`.

Each cell gives **start (s) / wall (s) / worker peak (GiB)** relative to
the verifier clock. Workers in different lanes overlap.

| Stage | Trial 1 | Trial 2 |
|---|---:|---:|
| B0V1Select | 0.001 / 2.757 / 1.302 | 0.001 / 2.359 / 1.304 |
| Wire | 2.763 / 3.595 / 1.398 | 2.365 / 3.047 / 1.400 |
| Seed | 2.764 / 0.651 / 1.310 | 2.366 / 0.573 / 1.315 |
| PacketInput | 6.375 / 0.406 / 1.266 | 5.427 / 0.377 / 1.266 |
| Ordinary | 6.790 / 29.400 / 1.936 | 5.812 / 24.296 / 1.937 |
| Group0 | 6.799 / 19.848 / 1.500 | 5.820 / 20.617 / 1.513 |
| Group1 | 6.809 / 24.011 / 1.522 | 5.829 / 14.984 / 1.527 |
| Mapping | 26.657 / 4.001 / 1.843 | 26.448 / 2.990 / 1.844 |
| SourceSeed | 30.667 / 7.905 / 1.874 | 29.447 / 6.745 / 1.883 |
| Join | 30.830 / 0.664 / 1.271 | 26.459 / 0.653 / 1.282 |
| Attach | 31.504 / 0.625 / 1.281 | 27.122 / 0.443 / 1.281 |
| Loaded | 32.142 / 17.146 / 2.174 | 27.574 / 14.357 / 2.176 |
| CorePlan | 36.271 / 11.128 / 1.427 | 30.176 / 8.700 / 1.430 |
| ColumnPlan | 38.618 / 5.400 / 1.652 | 36.233 / 4.557 / 1.654 |
| SourceGroup0 | 44.064 / 17.210 / 1.636 | 40.829 / 14.426 / 1.637 |
| CoreGroup0 | 47.448 / 14.682 / 1.596 | 38.918 / 11.608 / 1.600 |
| SourceGroup1 | 49.335 / 19.892 / 1.614 | 41.972 / 16.299 / 1.625 |
| CoreGroup1 | 61.321 / 9.706 / 1.594 | 55.294 / 7.668 / 1.601 |
| CoreBind | 71.072 / 5.960 / 2.443 | 63.001 / 5.482 / 2.443 |
| RowCount | 71.117 / 0.492 / 1.277 | 63.045 / 0.501 / 1.277 |
| CoreJoin | 71.170 / 0.740 / 1.297 | 63.088 / 0.543 / 1.296 |
| Shape | 71.656 / 4.522 / 1.959 | 63.589 / 4.003 / 1.959 |
| SourceJoin | 71.956 / 0.500 / 1.270 | 63.672 / 0.511 / 1.270 |
| Independent | 72.500 / 0.576 / 1.271 | 64.227 / 0.393 / 1.271 |
| Translated | 77.076 / 1.955 / 1.694 | 68.522 / 1.739 / 1.694 |
| B0V1Kernel | 79.076 / 0.427 / 1.287 | 70.300 / 0.396 / 1.287 |
| RustSearchVerify | 79.547 / 3.427 / 1.411 | 70.734 / 2.905 / 1.411 |
| B0V1Audit | 83.034 / 1.904 / 1.616 | 73.692 / 1.680 / 1.616 |

The source workers' combined elapsed time fell from 91.757 s in CP10
trial 2 to 37.101 s and 30.725 s here. Including the new column proof
gives 42.501 s and 35.282 s. These are cross-run comparisons on
different hosts. The two IR stripes now cost 43.859 s and 35.601 s
combined. The last lane to finish in both trials ran the first IR
stripe, mapping, source setup, column proof, first source stripe and
second core stripe. The serial dependencies after that batch still
cost about 14 and 12.5 s respectively, including the order proof
(`CoreBind`) and final audits. The smaller margin is about 5 s.
Two successes do not establish a worst-case time bound.

Each trial passed 33 accounting tests, issued `b0_safe`, and rejected
six installation substitutions before search with exit 150 and no
claim or evidence. The controls covered `CoreBind.lean`,
`SourceIndex.olean`, `issue.py`, `ColumnPlan.lean`,
`ScaleAgreement.olean` and `SourceColumns.olean`. Each rotation proof
used 40 IR, 20 core and 20 source chunks. The compiled audit found
288 project modules, 21,198 constants and 2,432 imports with zero
banned dependencies. `Run.verified` reported only `propext`,
`Classical.choice` and `Quot.sound`. The original statement, #608
order check, ordinary checker proof, independent closure and custody
checks remain in force.

The [first probe](https://github.com/vrai-lang/vrai/actions/runs/50773756151)
failed to elaborate its timer. Earlier installation builds stopped on
[two omitted helper lemmas](https://github.com/vrai-lang/vrai/actions/runs/50775390494)
and [ambiguous row types](https://github.com/vrai-lang/vrai/actions/runs/50777367304).
The measurements above exclude those failures. This is isolated
experimental issuance. No larger installed model was attempted.

## Driver integration CP12

**Both fresh installed captures issued through `Run.verified`.** Only
one met the 75 s engineering target. The slower verification had 3.361 s
left under the 90 s guard. The [second attempt](https://github.com/vrai-lang/vrai/actions/runs/50778952821/attempts/2)
repeated both `issue` jobs at the identical code revision `dbf5c6588`
on new Ubuntu 24.04 x64 runners. Each started with an empty installation
directory, built against frozen B0 `cd26ecc94` and ran one Rust search
per input. The two CP11 captures are excluded from these figures.

| Measure | [Trial 1](https://github.com/vrai-lang/vrai/actions/runs/50778952821/job/156714854040) | [Trial 2](https://github.com/vrai-lang/vrai/actions/runs/50778952821/job/156714853242) |
|---|---:|---:|
| AMD EPYC | 9V45 | 9V74 |
| Cold installation (s) | 913 | 1,099 |
| Rebuilding 406 shared modules, included above (s) | 556.626 | 664.001 |
| Two-state control verification (s) | 18.572 | 25.215 |
| Rotation CLI including search and verification (s) | 68.369 | 88.496 |
| Rotation verification (s) | 66.869 | 86.639 |
| Margin under 90 s (s) | 23.131 | 3.361 |
| Aggregate verification peak including monitor (GiB) | 6.100 | 6.115 |
| Main three-lane batch (wall s) | 50.280 | 64.972 |
| Main three-lane batch (CPU s) | 134.509 | 168.938 |
| All verifier workers (CPU s) | 157.269 | 197.663 |
| Source address lookup, 195,626 probes (s) | 0.177 | 0.262 |

The packet and invocation identifiers were distinct across all four
rotation receipts at CP11 and CP12.

| Trial | Packet SHA-256 | Invocation |
|---|---|---|
| 1 | `ab434f9b5f5afcc225900b34ea8cd93647b6c9b6da902385ef80757f615b382f` | `43ae51b5f9f0e2e4e302665b96a71e30c1dc4e475a6d87995bc3f0358ef3e835` |
| 2 | `5a7649db9d895595c4e1de8fb38d00c768bcc66dfc6e3210a4c352a20a83d388` | `66b734e2e575a025c864a5150c54bc6849c9868efd53b0e52242689e71398db4` |

Each job passed all 33 accounting tests and the positive `b0_safe`
control. All six CP11 installation substitutions per job returned
exit 150 before search without evidence. Each rotation passed #608,
the packet and custody checks, and the compiled dependency audit for
288 project modules, 21,198 constants and 2,432 imports, with zero
banned dependencies. The proof required all 40 IR, 20 source and 20
core chunks, ordinary acceptance and the independent source result.
Both `Run.verified` audits reported only `propext`, `Classical.choice`
and `Quot.sound`. There was no fallback or change to the 7 GiB guard.

### Stage measurements

Each cell gives **start (s) / wall (s) / peak (GiB)** for one stock
Lean process. Starts are relative to the verifier clock. The aggregate
guard uses lane high-water marks and the monitor, so adding the peaks
of sequential processes would overcount.

| Stage | Trial 1 | Trial 2 |
|---|---:|---:|
| B0V1Select | 0.001 / 2.055 / 1.304 | 0.001 / 2.907 / 1.301 |
| Wire | 2.060 / 2.707 / 1.379 | 2.913 / 3.834 / 1.380 |
| Seed | 2.061 / 0.547 / 1.267 | 2.914 / 0.669 / 1.292 |
| PacketInput | 4.786 / 0.419 / 1.266 | 6.761 / 0.480 / 1.266 |
| Ordinary | 5.211 / 23.301 / 1.919 | 7.249 / 26.797 / 1.939 |
| Group0 | 5.218 / 17.804 / 1.478 | 7.257 / 23.061 / 1.504 |
| Group1 | 5.225 / 13.944 / 1.522 | 7.267 / 22.044 / 1.521 |
| Mapping | 23.028 / 3.122 / 1.844 | 30.326 / 3.783 / 1.843 |
| SourceSeed | 26.158 / 4.779 / 1.895 | 34.147 / 5.693 / 1.888 |
| Join | 23.035 / 0.648 / 1.281 | 30.334 / 0.772 / 1.279 |
| Attach | 23.690 / 0.585 / 1.281 | 31.114 / 0.547 / 1.281 |
| Loaded | 24.282 / 14.251 / 2.174 | 31.669 / 15.944 / 2.176 |
| CorePlan | 28.565 / 7.725 / 1.427 | 34.108 / 11.393 / 1.421 |
| ColumnPlan | 30.966 / 4.023 / 1.658 | 39.875 / 5.227 / 1.652 |
| SourceGroup0 | 35.020 / 14.221 / 1.635 | 45.138 / 19.258 / 1.625 |
| CoreGroup0 | 36.323 / 9.457 / 1.627 | 45.538 / 10.971 / 1.627 |
| SourceGroup1 | 38.566 / 14.822 / 1.632 | 47.648 / 16.124 / 1.624 |
| CoreGroup1 | 49.269 / 6.215 / 1.602 | 64.431 / 7.782 / 1.602 |
| CoreBind | 55.517 / 4.974 / 2.443 | 72.248 / 5.726 / 2.443 |
| RowCount | 55.548 / 0.458 / 1.277 | 72.285 / 0.552 / 1.276 |
| CoreJoin | 55.581 / 0.696 / 1.297 | 72.322 / 0.711 / 1.296 |
| Shape | 56.038 / 3.804 / 1.959 | 72.874 / 4.339 / 1.959 |
| SourceJoin | 56.314 / 0.489 / 1.270 | 73.069 / 0.578 / 1.270 |
| Independent | 56.833 / 0.552 / 1.271 | 73.683 / 0.605 / 1.271 |
| Translated | 60.520 / 1.510 / 1.694 | 78.010 / 1.915 / 1.694 |
| B0V1Kernel | 62.060 / 0.426 / 1.287 | 79.961 / 0.552 / 1.287 |
| RustSearchVerify | 62.516 / 2.645 / 1.411 | 80.549 / 3.727 / 1.411 |
| B0V1Audit | 65.201 / 1.622 / 1.616 | 84.325 / 2.259 / 1.598 |

### Reassessment

The [CP11 kernel profile](#what-the-kernel-spends-time-on) measured
source step, diagnosis and complete checking on the same slices.
The data did not support adding a shared-step lemma. It also measured
the IR and core paths separately. In these two installed trials,
combined IR worker times were 31.748 and 45.105 s, core workers took
15.673 and 18.753 s, and source workers including the column proof took
33.067 and 40.609 s. These sums describe work in parallel lanes.

The critical lane in both trials ran `Group0`, mapping, source setup,
column equality, `SourceGroup0` and finally `CoreGroup1`. In trial 2,
`CoreGroup1` waited 18.930 s after its input became available while
the lane completed source work. The last core block finished at
72.213 s. Order, shape, joins, assembly, issuance and the final audit
took another 14.426 s. Address lookup took less than 0.3 s.

**Estimated follow-up cost, subject to direction.** Allow 2–3 checkpoints
to schedule ready core blocks and the independent order and shape
checks across the existing three lanes, test failures at the new
boundaries and repeat the two cold measurements. Keep all dependencies
and the conservative memory accounting. Merely moving the second core
stripe to a fixed lane would have worsened CP11 trial 1 by about 0.8 s
at unchanged worker durations. The slower CP12 batch used 168.938 CPU s.
Even perfect scheduling inside that batch at fixed CPU cost could save
at most 64.972 − 168.938 / 3 = 8.659 s, leaving about 78 s overall.

If overlap with the subsequent checks is insufficient, estimate a
further 4–6 checkpoints to profile IR record evaluation, prove generic
reductions against the existing successor and local checks, and remeasure.
With the current barriers, reaching 75 s on trial 2 would require
removing at least 8.94 CPU s from the main batch even with ideal balance
and unchanged work elsewhere. This estimate assumes fixed work per
worker. Larger installed models remain deferred.
