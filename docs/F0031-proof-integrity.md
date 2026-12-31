# F0031. What a proof must establish before the command can report it

Status: Draft for discussion

This draft asks three questions about one experimental f0 run. Did the contract
change? Did the kernel check a proof of that contract for this request?
Did the command report exactly that result? Start with fair past. Reuse the
[F0024 statement freeze](F0024-agent-loop.md#experimental-lean-statement-freeze)
and the existing f0 checks. Expose the comparison and replay through a
proposed `vrai audit` command. Use stock `leanchecker` for replay and the
current isolated Linux environment for the pilot. This draft changes no
verdict, default, signed claim, review requirement, CI workflow or coverage
count.

**What varies | What is proved | Who supplies the invariant**

Legal runs and failure positions in one fixed model | its existing fair-past
claim or a checked refutation | the author supplies the property, fairness and
any invariants. Numeric bounds, participants, collection sizes, topology,
data domains and message shapes stay fixed per request.

## A change a reviewer should be able to explain

In [history.spock](../ci/language_pairs/first/history.spock), reaching 2
requires having visited 1. The normal action goes through 1. The skip action
goes straight from 0 to 2. Both models have a fairness clause.

A contributor can replace the search algorithm. The positive case still has
to demonstrate the property. The negative case must supply the actual prefix
`[0, 2]`, the failing index 1 and a legal fair continuation. The ordinary
result alone cannot establish that continuation. A bad prefix trapped on
unfair runs is a separate control. Neither example above exercises that trap.

Now suppose a helper stops applying the expanded fairness clauses. The proof
could still compile against the changed predicate. The reviewer needs to see
the path from the result to the changed definition, even if the theorem's
printed type looks identical. Conversely, replacing a proof with another
proof of the same statement under the same imports should not require a new
statement signature.

## Existing checks and the proposed connection

| Question | Evidence already available | What to connect |
| --- | --- | --- |
| Which statement was reviewed? | [Human sign-off](../REVIEW.md), [P1 input inventories](../formal/experimental/f0/frontend/v11/p1.py) and [kernel statement extraction](../formal/SpecFreeze.lean) | Pin the elaborated statements used by this route against a separately retained baseline. Identify the first differing dependency. |
| Which proof ran? | [Soundness theorems](../formal/experimental/f0/frontend/v11_past/fair_prefix/FairPastCert.lean) and [release audit](../formal/experimental/f0/frontend/cli/Release.lean) | Replay the actual generated theorem for the request with a checker independent of the candidate build. |
| Which result reached the user? | [Second read and receipt](../formal/experimental/f0/frontend/cli/FairPastConfirm.lean) and [Rust result checks](../spock/crates/spock/src/source_certificate/fair_past.rs) | Test the installed command against mismatched, missing and substituted evidence, including alternate exits. |

F0024 selects theorems in a Lake package. A generated f0 job has a different
shape. Its theorem contains a particular graph and answer. Freezing one such
instance as the contract would reject the next legitimate model. A hash of a
whole source file would also change on proof-only edits.

## Proposed interface

Use stock Lean 4.37.0
[`leanchecker`](https://github.com/leanprover/lean4/blob/v4.37.0/src/LeanChecker.lean)
for kernel replay. [#2049](https://github.com/vrai-lang/vrai/issues/2049)
would create the Rust package `vrai-audit` in `spock/crates/vrai-audit`,
with a binary named `vrai`. The following commands describe its proposed
experimental interface.

| Example | Scope of a successful check |
| --- | --- |
| `vrai audit --baseline B --inventory I --objects DIR FairPastCert` | The specified compiled objects satisfy the stable checks. Report their digests only, with no source revision attribution. |
| `vrai audit --baseline B --inventory I --revision S FairPastCert` | The checks passed on objects from a clean, isolated build of source revision S. |
| `vrai audit --baseline B --inventory I --revision S --request history_bad.request history_bad.proof` | That build's generated proof and captured command result match the independently recorded request. |
| `vrai audit --baseline B --inventory I --revision S --structural` | The observed writers and routes matched the inventory. No proof replay. |
| `vrai audit --baseline B --inventory I --self-test` | The pilot controls below produced their expected results. No verdict about a submitted model. |

The reviewer selects a trusted revision independently and runs **its** audit
binary. Supply B (approved statement records, digests and tool pins) and I
(module names, roots, allowed imports and axioms, routes and writers) from outside the
candidate tree. Check both against digests retained at that trusted revision.
Never discover either in the candidate, follow its paths or regenerate the
baseline on a mismatch. A first recording awaits independent review.
Missing inputs leave the check incomplete. A substituted input fails it.

Module mode accepts one or more exact inventory names. Require exactly one
of `--objects` and `--revision`. Reject empty, unknown or ambiguous targets.
In module mode, `--revision S` builds the full Git commit S from clean
sources in isolation with pinned dependencies, no inherited objects or
writable shared cache. Check the tree with Git replacement refs disabled.
Never accept `--objects` as provenance for S.

In request mode, `--revision S` checks the revision and tree in the
reviewer's authenticated capture without rebuilding or repeating search.
The reviewer controls three steps outside the candidate's reach.

1. Freeze the raw inputs and invocation options described below. Build S
   as above and run the installed command once under the capture harness.
2. After exit, seal a manifest binding S, tree, tools, build options,
   executable, frozen inputs, actual generated sources and object hashes,
   receipt, stdout and exit from that run.
3. Finalize the external `--request` record with the frozen inputs and
   manifest digest. Offline, verify that pin before trusting the manifest,
   then compare every artifact to it. Never accept a pin from the evidence
   directory or let the candidate supply its own record.

**Trust base.** We rely on human review of the semantics, B and I, the
reviewer's builder, capture harness and custody of the pins, Git, the host,
container runtime and pinned image, the pinned toolchains and dependencies
(including Python), the trusted parser, resolver, exporter, decoders and
`readFair`, and the checks in `vrai-audit`, the type comparator, SpecFreeze,
`leanchecker`, Lean's object reader and kernel. This checks one observation.
It does not establish the correctness of the installed binary on other runs.

Print a short diagnostic or one versioned `--json` report. Include mode,
scope, identities and hashes, checked roots, omissions, observed model
outcome, first failed stage and reason. Exit 0 means the requested check
passed, 1 rejects evidence, 2 means incomplete (including unavailable
tools, missing inputs or timeout). A genuine refutation gives `spock check`
exit 1 and `vrai audit` exit 0. A missing proof says nothing about the model.
A proposed `just proof-integrity` recipe prepares fixtures and invokes the
same command. Keep acceptance logic in the auditor.

## Implementation

### 1. Freeze stable statements

Select `FairPastStatementV11.positive_sound` and
`FairPastStatementV11.negative_sound` from `FairPastCert`. Compare the
elaborated types, definitions, reduction rules and import records against B.
Require paths to the [claim, reader and fairness context](../formal/experimental/f0/frontend/v11_past/fair_prefix/FairPastStatementV11.lean).
The hypotheses also reach the Boolean certificate checks. Optimizing
`positive`, `negative` or `replay` may change the digest even when the claim
is unchanged. Report the first differing record and dependency path by
comparing retained records, beyond the existing aggregate digest.
Report [P1](../formal/experimental/f0/frontend/statement_v11/p1_fair_past.json)
source drift separately. P1 pins the statement module, not the certificate
module. Explain digest changes. Only a change in what is claimed proved
requires a new claim decision.

Use a separate f0 staging adapter alongside
[F0024 isolation](../ci/spec_freeze_isolated.py). Leave its Lake collector,
[SpecFreeze](../formal/SpecFreeze.lean) and required workflow intact.
After the builder exits, stage only expected regular files. Reject duplicate
or shadowing module names, missing roots and unexpected imports. Use a
fresh network-disabled checker with the pinned Linux image, read-only
objects and toolchain, no candidate executables, plugins or inherited paths.

Apply **both** checks to the stable roots and to the generated theorem
`FairJob.verified` in request mode. Resolve the stable roots from that
job’s actual imports. Use the same read-only objects throughout.

1. Run pinned `leanchecker --fresh` once per target module
   (`FairPastCert`, then `FairPastDecision` for a request). It replays the
   module and its transitive imports into an empty environment. Lean's
   [replay code](https://github.com/leanprover/lean4/blob/v4.37.0/src/Lean/Replay.lean)
   accepts axiom declarations, including `sorryAx` and custom axioms, and
   skips unsafe and partial declarations. It does not require a particular
   theorem to exist.
2. Require each named theorem and a successful trusted SpecFreeze audit
   including targeted replay. Follow dependencies **through proofs**.
   Reject reachable unsafe or partial declarations and any axiom outside
   `propext`, `Quot.sound` and `Classical.choice`. Require audit status
   `ok`. The [recording exception](../ci/spec_freeze.py) for `sorryAx`
   never applies. Check imports and declared axioms against I as well.
   Omit proof bodies only from the stable statement digest.

### 2. Replay this request

**Capture.** Before running the candidate, retain the raw entry source,
import tree with paths and root, model, flags, limits and effective settings.
Use an opt-in capture hook to retain the exact bytes sent over stdin,
the ordinary result, generated source, objects used by confirmation and
`audited.json` before [Run::finish](../spock/crates/spock/src/source_certificate/run_limits.rs#L195-L201)
deletes the temporary directory. Preserve cleanup and time limits.
The external harness records the installed command's stdout and actual
exit separately, then seals the manifest as described above. Isolate
each request because both outcomes use the same theorem name. Reuse
[#520](https://github.com/vrai-lang/vrai/issues/520) for evidence transport.
Keep source-bearing records private.

**Reconstruct.** In a separate process that cannot see candidate objects,
use the trusted revision's Rust parser, import resolver and
[graph exporter](../spock/crates/spock/src/source_certificate.rs#L2255-L2272)
on the captured raw inputs. Require the resulting graph to equal the one
sent to f0. A candidate can otherwise turn `skip` into `normal` for both
the engine and the proof. Load only the trusted toolchain and trusted
revision's [Surface.Json](../formal/Surface/Surface/Json.lean),
[V11Witness](../formal/experimental/f0/frontend/v11/V11Witness.lean),
`readFair` and their dependencies. Decode the graph with `Surface.decodeGraph`.
Derive the selected request and duties independently. Check the f0 input
against the recorded model, effective options and ordinary observation.
The trusted parser, exporter and decoders remain assumptions. Agreement
cannot establish their correctness.

**Compare.** Decode the installed stdout, including `result.receipt`.
Check the experimental and unsigned markers, profile, model, statement,
request hash against the captured bytes, ordinary observation, duties,
inner and outer statuses and actual exit. Reject ambiguous encodings.
Require the receipt to agree with the captured audit. For `verified-full`
require exit 0, no failure fields and `.holds`. For `refuted` require exit 1.
Decode each `prefix` state with the trusted `decodeValue`, read `at` as n
and decode the complete `lasso` with `engineLasso`. Preserve order, repeated
states and the exact `back` index or null stutter. Require the ordinary
trace to match the prefix through n. The captured receipt supplies the lasso for comparison
with the proof.

Construct the expected closed `FairPastStatementV11.Claim` with these
independent graph, model, request and outcome values. Pass only literal
data across the process boundary. In the audited environment check that
the replayed `FairJob.verified` has this type, including the exact
`.refuted prefix n lasso` when applicable. A valid proof for another
request or another fair continuation fails this comparison.

**Reduce replay cost.** The [driver](../formal/experimental/f0/frontend/cli/check.py#L2532-L2541)
writes either [FairPastHolds](../formal/experimental/f0/frontend/cli/FairPastHolds.lean)
or [FairPastFails](../formal/experimental/f0/frontend/cli/FairPastFails.lean)
as `FairPastDecision`. Both import `FairPastReview`, which brings in
quotation, elaboration and `Surface.Json` via `CanonicalQuote` and
`SemQuote`. For the pilot generate the actual decision module with just
`import FairPastCert`. Emit plain constructor literals for the inputs,
certificate and outcome, the reader equation and the application of the
appropriate soundness theorem. Use explicit equality proofs in place of
the `kernel_rfl%` elaborator. Keep quotation and decoding outside the
module. Move any input macros still needed by confirmation to its own
imports. Confirmation and audit must consume the same compiled theorem.
Reject a replacement generated after the run.

### 3. Bind the visible result

The [fair-past validator](../spock/crates/spock/src/source_certificate/fair_past.rs)
checks the ordinary result, receipt, request digest, duties and witness.
Today it then parses stdout again into a generic JSON value and hands
the [shared emitter](../spock/crates/spock/src/source_certificate.rs#L3605-L3608)
that value and an exit code separately.

Give the validator sole construction of a Rust `VerifiedVerdict` with
private fields and no deserialization or unchecked construction. Require
typed validated data and successful run finalization. Derive output and
exit together from that value. Preserve the wire format and unsigned
marker. Keep refusals separate (`unverified`, 150), including default
refusal, timeout and failed proposals. No fallback, grade, projection or
ordinary answer may produce a certified status.

For `--structural`, inspect the pinned Rust compiler's emitted MIR for the
selected features. Trace [dispatch](../spock/crates/spock/src/main.rs),
ordinary and certified branches, the [timeout callback](../spock/crates/spock/src/source_certificate/run_limits.rs),
fallbacks and calls to output and exit functions against I. Report any
unresolved path as uncovered. This is a diagnostic. Exercise the installed
command too. Test privacy with a sibling module in a disposable binary
build and require the specific compiler error. A child test module can
access its parent's fields.

Compare ordinary Spock and the certified path on source occurrence,
ordered states and failure index wherever both report them. Preserve
disagreements as regressions against [source semantics](F0019-surface-semantics.md).
Offline replay checks one observed invocation. It neither certifies the
binary for all runs nor runs on every user invocation.

## Pilot and exit test

These are proposed experiments. Run each fault separately against a
passing control. Check the intended diagnostic. For offline substitutions,
also exercise the inner comparison with consistent packaging so a stale
file hash cannot mask a missing semantic check. For those controls only,
the test harness seals the altered run. For provenance tests keep the
original external record fixed. Exercise fresh replay independently for
each target and record its invocation and result before targeted replay.

| Change in a disposable checkout or run | Required observation |
| --- | --- |
| Omit a target or present duplicate modules | Name the missing or ambiguous target, never pass |
| Edit only a proof in the pinned statement module, keeping imports fixed | Statement digest unchanged, replay succeeds, P1 reports source drift |
| Weaken a reachable helper while keeping the theorem header | Identify the changed dependency and path even if the modified proof succeeds |
| Update the candidate baseline or inventory alongside the weakened helper | The external comparison still fails. Substituting B or I fails its pin |
| Pair old objects with changed source | Artifact mode reports only object digests. Revision mode rebuilds and exposes the change |
| Supply only a candidate-written manifest and matching local hashes | Missing external record gives exit 2. Presenting the candidate's manifest against a different trusted pin gives exit 1 |
| Replace `FairPastDecision.olean` after capture with different bytes proving the same request | Exit 1 on the object hash. Rehashing it in the manifest instead fails the external pin with exit 1 |
| Remove a required pin or tool, or time out the audit | Exit 2 in each case. A present but mismatched pin gives exit 1 |
| Add an unused import or declare an unused axiom outside I | Reject the inventory difference even if the target dependencies are unchanged |
| Change the candidate parser, exported graph, graph decoder or witness encoder to change the answer | Trusted export or reconstruction disagrees. A shadow decoder cannot load |
| Supply an invalid proof through an imported helper | Kernel replay fails despite an unchanged statement |
| Corrupt the proof body of an unrelated safe theorem outside the target closure in each replay target separately | The fresh stage itself rejects the module. Withhold its runner for each target separately and require exit 2 |
| Introduce `sorryAx` or a custom axiom directly and via a helper, in stable and generated proofs | Dependency audit rejects each even if fresh replay accepts it |
| Reach an unsafe or partial declaration from either proof | Dependency audit identifies the skipped declaration |
| Replace the generated theorem with a proof of `True` or exchange valid history proofs | Offline request audit rejects the theorem type |
| Keep the proof and alter captured status, exit, duties, prefix, index, lasso state or loop ending | Offline request audit rejects each, including a different valid lasso |
| Alter only `experimental`, `unsigned`, profile or request digest, cross `result.receipt` with another `audited.json`, or change only the ordinary trace | Offline comparison rejects each even with a valid proof and unchanged certified prefix |
| Construct a verdict outside the validator, write stdout directly, bypass dispatch or return success from the watchdog | Privacy or writer check identifies the breach |
| Cross receipts, shift the failure, break the closing edge, omit the audit or force a timeout | No certified answer from the installed command, including through fallback |
| Remove one route while adding another | Name the missing route even when totals match |

Require `history_ok` to give `verified-full` (0) and `history_bad` to give
`refuted` (1) with the prefix, index and fair continuation above. Both
offline checks must exit 0. Add a trapped prefix with no fair continuation
and require refusal. Repeat the positive and negative experiment on a
separately written model without changing the checker. Setup failures,
unrelated compiler errors and timeouts cannot demonstrate detection.

For later transfer to fair deadline, pin the certificate theorems **and**
a theorem such as `FairDeadlineStatementV11.claim_exclusive` in
[FairDeadlineOrigin](../formal/experimental/f0/frontend/v11_past/fair_due/FairDeadlineOrigin.lean#L263-L281).
Require a dependency path to `FairDeadlineStatementV11.Claim` there.
[FairDeadlineCert](../formal/experimental/f0/frontend/v11_past/fair_due/FairDeadlineCert.lean)
proves `Verdict` and omits this source binding. Reject a different valid
trigger on the same repeated-state history if the request fixed another.

## How to split the work

1. [#2049](https://github.com/vrai-lang/vrai/issues/2049) owns the binary,
   parser, JSON schema, isolated staging and replay runner. Deliver module
   comparison and the shared self-test harness with stable-root controls.
2. [#2050](https://github.com/vrai-lang/vrai/issues/2050) adds request mode,
   capture, literal generation, trusted reconstruction, offline mutants
   and cost measurements. Use the shared runner and stable checks.
3. [#2051](https://github.com/vrai-lang/vrai/issues/2051) adds the typed
   output boundary, structural mode and installed controls. Reuse the
   [ordinary controls](../spock/crates/spock/tests/fair_past.rs) and
   [certified pairs](../formal/experimental/f0/frontend/cli/test_fair_past.py).
   Include the trapped prefix and independent model.

Keep prototypes disjoint. #2049 can start independently. Land the
fair-deadline driver first in `cli/check.py`, `main.rs` and
`source_certificate.rs`. On that head, #2050 owns the capture changes in
`cli/check.py` and `source_certificate/fair_past.rs` and any exporter
extraction in `source_certificate.rs`. After capture lands, #2051 takes
`source_certificate/fair_past.rs`, `main.rs` and `source_certificate.rs`
and repeats the capture controls on the integrated command. Integrate
both modes against #2049's shared interface.

Each issue adds its controls
to `--self-test`. Report missing groups as incomplete. Close the pilot
only when an independent reviewer reproduces all three results at one
revision and can identify the trusted inputs. Leave any uncovered route
outside enforcement. A required CI check would be a separate decision.

## What progress means

Keep a machine-readable inventory keyed by command, flags, claim and
outcome. Record the expected module roots, permitted writers, evidence
revision and status of structural checks, replay and delivery separately.
Derive the observed route set independently from the command dispatcher.
Track routes with both outcomes exercised, independent replay and checked
delivery. Keep an explicit reason and next test for each uncovered route.
Compare identities across revisions so that adding one route cannot hide a
regression in another. An added route starts uncovered. Removing an entry
requires evidence or a recorded retirement.

This inventory measures assurance of delivery. It cannot improve language
coverage, the 294-model result, invariant discovery or every-size proofs by
itself. [F0030](F0030-proof-direction.md) governs those measures. Preserve one
automatic policy based solely on requested sources and imports. Hand-written
mutants and fixture names belong in tests only.

## Costs, alternatives and prior art

Measure the current and literal-only modules on both history cases and a
larger fair-past model approaching the state limit. Record module counts,
object bytes, clean and warm wall time, CPU time and peak RSS for staging,
each fresh replay, targeted audit, reconstruction and output comparison.
Report total overhead relative to the installed command and fit against
the intended runner's time and memory limits. Check equal outcomes and
mutant detection before relying on savings. The import path shows why
replay could be expensive. It gives no timing or guarantee of a speedup.

Keeping only the existing per-route tests is cheaper but leaves reviewers
to connect the contract and the executable by hand. Freezing every proof
body would make routine proof repair expensive without showing whether the
proposition changed. Proving the search algorithm correct would still leave
the command boundary to check.

### What to borrow from Vane

[Vane](https://niteria.github.io/posts/vane-formal-verification-in-the-age-of-clankers/)
separates speculative optimization from permission to emit an artifact.
At revision `f1202f767e`, its [Lean auditor](https://github.com/aurora-silicon/vane/blob/f1202f767ee1241df9a3133b35481a099c208e7b/Test/Audit.lean#L468-L510)
pins theorem dependencies. It also [checks the permitted writer signatures](https://github.com/aurora-silicon/vane/blob/f1202f767ee1241df9a3133b35481a099c208e7b/Test/Audit.lean#L1509-L1540).
The [writers](https://github.com/aurora-silicon/vane/blob/f1202f767ee1241df9a3133b35481a099c208e7b/Vane/Cli/Emit.lean#L195-L248)
require verified inputs. Vrai's analogous boundary is the reported verdict.
Vrai must also bind a newly generated proof to each request.

**Defer Nix for the pilot.** Vane's [flake](https://github.com/aurora-silicon/vane/blob/f1202f767ee1241df9a3133b35481a099c208e7b/flake.nix#L318-L408)
packages dependencies and schedules separate audits and kernel checks.
Vrai already separates build and verification in network-disabled containers
with a digest-pinned image and a base-selected Lean toolchain. Keep that
isolation and measure clean and warm runs. Revisit packaging if the same
pinned inputs cannot be reproduced on a second runner, or dependency setup
dominates measured replay time. Record the differing inputs or timing
breakdown before proposing a migration.

Use the existing [statement audit](https://github.com/vrai-lang/vrai/issues/577) and
[release guarantee](https://github.com/vrai-lang/vrai/issues/273) as the
broader work. This pilot does not replace either.

## Questions for discussion

* Can the existing extractor consume f0's built modules in isolation without
  changing its trusted inputs? Demonstrate the smallest failing dependency
  if it cannot.
* What incremental cost does replay add for a successful run and a
  refutation? Decide where to enforce the check after measuring both.
