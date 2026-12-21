# F0029 verification of Rust search evidence

The experimental [#585](https://github.com/vrai-lang/vrai/issues/585)
foundation proves two closed results on the retained Lost Update packets.

| Selection | Result | What the kernel checks |
| --- | --- | --- |
| `one_proc` | `closure 3` | IR cover and safety, F0020 transfer to the production model, F0029 finite certificate and independent source safety |
| `two_procs` | `invariant "State::no_lost_update" 0 0 5` | Direct IR replay, production named failure, F0029 replay and source violation with engine diagnosis agreement on the same five chronological rows |

## Additional experimental packet, tcommit.three_rms

The input to checkpoints 1 to 8 is the retained 34-state capture with
SHA-256 `0a47774f8bc6d7435f63e2833e4c7fa5b60dd8a7645ad8ecef4818b7d97b7a8f`.
`just experimental-tcommit-stage packet sha out` takes a capture path,
its independently supplied digest and a new output directory. It reads
the packet once and prepares the two module lists and quoted inputs.
Staging alone gives no verdict. The retained-input check has no issuance
path. The installed experiment below takes a new Rust observation.

| Evidence | Shared proof | What the instance supplies |
| --- | --- | --- |
| IR, F0020, finite and independent source checks | `Kernel.checked` on the quoted packet | Executed IR, requests, states and proposed core from that packet |
| Plain production check | `Selected.enter`, `entered`, `callsContinue`, `Bodies.pass`, `sweep_accepts` | Actual scheduled bodies, both drains, settings and recursion on the final state |
| Recording and translation | The [#576](https://github.com/vrai-lang/vrai/issues/576) family proof at the exported size | The transaction-commit map, helper functions, action and predicate derivations, plus exact graph, selection and candidate equality |
| Inventory | [Shared lookup, claims and uniqueness proofs](../../formal/experimental/f0029/RustSearchInventory.lean) | Recorded resolutions, declaration table, generated prefix, predicate terms and packet-specific `align` |

The six-method order check stays with Lost Update. Its leaf-only
recursion argument does not cover `next → decide → can_commit`.
The transaction-commit family proof uses a bounded traversal of the
actual reference graph. The [plain proof](../../formal/experimental/f0029/RustSearchSweep.lean)
uses the same traversal theorem with recording off. The executable
proposes an ordered list of calls. The kernel checks all seven scheduled
bodies, the empty first pending queue, the settings pass including its
second drain, and equality of the entire resulting reference map with
the map built from those edges. It proves bounded traversal for every
caller, including keys absent from the proposed list. Calls across
different callers need no relative order. A proposed direct cycle fails.

The [family adapter](../../formal/experimental/f0029/RustFamilyPacket.lean)
starts at `FamilyAcceptedFull`. Its 58 pre-existing additional modules
come from `5631c587d`. It omits the every-size driver's input adapter
and does not import any Lost Update packet proof. The family theorem
supplies recording-mode checking and production translation only.
`attachFamily` requires plain acceptance and request alignment. Both
are discharged by [the closed proof](../../formal/experimental/f0029/RustFamilyEstablished.lean).
The packet has one written occurrence of `State::consistent` in slot
zero, with deadlock checking disabled. The same alignment theorem also
rejects a changed occurrence, missing action or function sites, a
generated slot substituted for the written one, and a doubled list.

### Checkpoint 8 reassessment

The downstream [audit](../../formal/experimental/f0029/RustFamilyAudit.lean)
proves `Established capture.1 (.closure 34)` and the selector equality.
Only `propext`, `Classical.choice` and `Quot.sound` occur in its axiom
report. The closed verifier imports neither the expected count nor
the audit. After compiling `shared.list`, `anchor.list` and the separate
`RustFamilyAudit` leaf, `just experimental-tcommit-imports packet sha report`
compares the leaf's `proof-imports.json` with freshly staged sources.
All 358 project modules matched. A planted Lost Update fixture import
failed the comparison. Staging also refused a wrong digest and a valid
packet for a different selector.

Measured with stock Lean 4.37.0, one worker, sequential guarded checks
at 16 GiB. Times sum the guard's wall measurements for the successful
modules in the final graph. Byte-identical parents were reused between
checkpoints. These are build costs, excluding staging and installation.

| Part | Modules | Seconds | Peak process GiB |
| --- | ---: | ---: | ---: |
| Required shared parents | 292 | 408.71 | 1.33 |
| Existing family proof specialized to the export | 58 | 101.99 | 1.47 |
| Packet, candidate and row checks | 1 | 19.77 | 7.23 |
| Shared declaration pass, inventory, edges and plain sweep | 4 | 26.14 | 1.65 |
| Family packet, alignment and closed endpoint | 3 | 4.11 | 1.26 |
| Downstream audit | 1 | 0.67 | 0.95 |

The marginal verifier cost beyond the shared parents and existing
family proof was 50.02 seconds. No changes to the 58 imported proof
files or new per-method proof scripts were needed. The three adapter
modules contain eight theorems. They consume the family component
interface, its direct single-file model and its empty generated prefix.
The four family module choices (commit action, consistency predicate,
absent range checks and one goal) and the three-manager test expectation
remain specific to this selection. This gives no automatic translation
proof for a protocol lacking a family derivation.

Both Lost Update paths rebuilt through their existing closed results,
receipt controls and eight statement checks apiece. The compiled
inventories matched. The Lean controls rejected 39 source receipt
mutations and the crossed packet failed at kernel equality and
the axiom audit. As a separate reuse test, the exact same two new edge
and sweep files also checked plain acceptance on those packets in
14.07 and 13.87 seconds, without replacing their production proofs.

### Scaling benchmark for [#553](https://github.com/vrai-lang/vrai/issues/553)

On the retained 34-state packet, the single `RustSearchKernel` process
used 7.23 GiB peak RSS and 19.77 seconds. This measures packet quotation,
the candidate, F0020 and the row checks together. It does not isolate
source closure, include production translation or measure installed
latency. Use the digest above for a like-for-like comparison. A chunked
replacement must still bind the same rows to the engine observation and
prove every outgoing edge, including edges between chunks. Removing a
noninitial successor and repairing the count must still fail.

The [follow-up experiment](f0029-tcommit-scaling.md) separates the
two IR scans and the independent source scan. The installed checker
uses these proofs for both closures. The replay still checks the
ordered trace as a unit.

### Installed proof selection

The installation builds 324 shared modules, including 26 family parents
that do not depend on either input quotation. The sealed checker compares
the requested model with the executable proposal. `three_rms` selects the
fixed-size family proof with deadlock disabled. Other disabled selections
attempt the existing direct proof. Only the reviewed handshake closure and
halt replay qualify for the enabled scalar proof. Both routes bind the
selection, source graph and export. The selector confers no authority. The kernel checks
the quoted packet and candidate, and the final theorem checks a second
quotation against that same packet. Only the first import of
`RustSearchVerify` changes between paths. All end at
`Run.verified : Established capture.1 capture.2`.

The scheduled plain pass, the request inventory lemmas and the final
receipt interface are reusable. The family route uses the existing
`FamilyManagerMap`, `FamilyCommit*`, `FamilyAbsent` and `FamilyOneGoal`
derivation for recording and translation. The staging aliases select
those proofs. The verifier does not infer a translation from a model
name, assume that a three-manager cover has 34 rows or issue an
every-size claim. The retained-packet expectation in `RustFamilyAudit`
stays outside the checker. The family plan has 40 input-dependent modules
including the row proof. Lost Update has 21. The checker compares compiled
imports to the selected plan at both the production and final endpoints.

## Reproduction

Run `just experimental-f0029-foundation` at the repository root. Use
Python 3.10 or later, the Rust 1.97 toolchain, and stock Lean 4.37.0
on PATH via elan. Install the toolchains before starting. The Rust
tests require the locked crates. Lean uses only the pinned distribution
and files from this checkout, with one worker and a 16 GiB limit per
check. The build uses a fresh temporary directory and deletes it on exit.

* `just evidence-test` checks the existing experimental report contract,
  collector and strict CLI custody controls. The Rust tests use a checker
  double at the process boundary. Live B3 collection, checking a retained
  invocation and issuing a claim belong to the separate driver gate.
* `just experimental-f0029-sources` stages inputs, verifies the
  [source pins](../../ci/experimental/f0029/sources.sha256) and checks
  the source firewall including a planted fixture import. It requires
  neither Lean nor a Git checkout.
* `just experimental-f0029-verify` repeats source validation, compiles
  the verifier and checks both packets, the compiled import graphs, the
  receipt consumers, the exact source fixture and the rejection controls.
  The two JSON inputs are fixed test vectors. Rechecking them gives no
  new evidence that a particular invocation occurred and writes no claim.

The integrated sources come from the production proof at `50917b9b7`
and consumer through `2bb1cc32a`, the numeric parents at `14b535981`
and the source API and classifier at `410e3dfee`. The range endpoint fix
in [PR 588](https://github.com/vrai-lang/vrai/pull/588) at `9c57d5d13`
changes two verifier inputs, `Pipeline.Surface.Tr.Expr` and
`Pipeline.Surface.Tr.Model`. Both are pinned at the fixed versions.
Those identifiers record provenance only. The verifier gate does not
fetch a branch, inspect Git objects or reuse project build products.

## One input

The experimental B3 driver owns invocation custody. It independently
records and rechecks the exact parent request, tool
pins, nonce, graph, bindings, lowering, settings, execution events and
public outcome. It validates the original JSON bytes, including duplicate
keys, before staging a private `rust-run.json`. The consumer has no search
entry point. Only B3 can distinguish the path actually observed from a
different legal path to the same failure.

[Packet](../../formal/experimental/f0029/RustSearchPacket.lean) reads
the frozen wire fields, ordered options and resolved invariant keys.
It retains the original IR declaration sites before decoding the program
and uses `CertifiedRun.readRows` for lossless tagged values. The typed
packet keeps the observed identity, witness origin, mandatory inventory,
cache status, raw exit and unexamined requests. Quotation, parsing,
serialization and transport are trusted. The digest must cover the exact
input bytes, never a reserialization of the typed packet.

[Links](../../formal/experimental/f0029/RustSearchLinks.lean) requires
the plain checker, recording pass, production translation, executed
program load, F0020 validation, F0029 producer and initialization, and
an engine-linked `Scope.Bound` on the actual parent options.
`Links.deadlockPolicy` connects the ordered inventory to the executed
IR, Scope, translation and source header. Initialization and type checks
are mandatory even with zero generated predicates. Enabled closures
and mandatory replays also require deadlock as the third entry. Named invariant replay
requires the disabled policy. See the [wire contract](f0029-rust-evidence.md).

Each occurrence is aligned by position, before comparing names. Resolve
the written path with the path span. Match the whole expression span and
list entry against the classifier. Match the resolved function ID, file
and declaration span against the Rust request and IR table. Check the
generated prefix against production, F0029 and the source slots. Two
positions may refer to the same unique declaration. The legacy
single-name selector cannot express that case.

## What the endpoint must establish

[Rows](../../formal/experimental/f0029/RustSearchRows.lean) derives
both state representations from the same IR values. F0020's `bk` maps
to the tuple and sum layout. The independent source semantics receives
nominal records, retaining field order, map entries, atom ordinals and
nullary constructor tags. Other nested shapes are refused. `SameRows`
relates all three lists position by position.

| Case | Required by [Evidence](../../formal/experimental/f0029/RustSearch.lean) |
| --- | --- |
| B1 | Require a nonempty, duplicate-free cover with the observed count. Use `CertifiedRun.cover_ok` and `safe` for IR coverage and safety. Apply `checkLowering_sound` to obtain production safety. Sort only the F0029 lookup index, check its traversal is a permutation of the mapped cover and apply `Finite.certify` with `checkTree_sound`. Pass the original source order to `checkSafe` and `source_closure`. |
| B2 | [Direct IR replay](../../formal/experimental/f0029/RustSearchIR.lean) checks initialization, each actual constrained edge, clean prefix expansions and the first false invariant with defined step and predicates. F0020 safety transfer cannot identify a trace. Reverse the core rows once for both production named replay and F0029 replay. Derive the occurrence and physical slot from checked evaluation, require `Binding.reads` and the reported name, then check the chronological source trace with `checkReported` and `source_reported`. Other requests remain open. |

For an enabled mandatory replay, require the engine to report deadlock.
The chronological IR path must reach a nonterminal state with defined,
true invariants and a successful empty expansion. The same rows feed the
translated and F0029 checks in reverse order and the independent source
check in chronological order. The receipt projects `ElabUnsafe`. No named
invariant, occurrence or physical slot represents this obligation.

**Failure priority.** Rust can report a false invariant before expanding
the last state. Source replay prioritizes a step fault and then a
predicate fault over a false predicate. B2 checks that the final IR
expansion and every invariant evaluation are defined. It retains the
actual row conversion and requires `checkReported` for the reported
physical slot. The [engine order](../../formal/experimental/semantics/SemEngine.lean)
checks slots in physical order before a step fault and then deadlock.
`source_reported` supplies `FiniteViolation` and `EngineNames` for those
same rows, plus the binding agreement and occurrence reading. The two
refusal statements use `checkReported_iff`. `refuse_mismatch` retains
the source replay refusal. `refuse_disagreement` rules out certification
at any slot when the final orders disagree. No fallback may relabel the
failure. Correspondence of `engineDiagnose` to the Rust implementation
is trusted and probe-checked. B3 must still bind the observed report.

The [quotation](../../formal/experimental/f0029/RustSearchQuote.lean)
reads one packet and proposes a result by evaluation. The
[concrete target](../../formal/experimental/f0029/RustSearchVerify.lean)
asks the stock kernel to establish that result on the quoted packet.
An executable success or a generic theorem with an unproved premise
cannot close this gate. The proof composes the production passes with
the packet proof and checks equality to the final quotation. An opaque
operation or exhausted budget leaves the input uncertified.

## Downstream receipt interface

The B3 proof target stays `Run.verified : Established capture.1 capture.2`.
Import [RustSearchReceipt](../../formal/experimental/f0029/RustSearchReceipt.lean)
downstream of that proof. The statement lives in `F0029.RustSearch`.

```lean
theorem Established.receipt {p : Packet} {r : Result} (h : Established p r) :
    ∃ s : _root_.Scope.Receipt SourceSem.Val, ReceiptFor p r s
```

Use `obtain ⟨s, h⟩ := Run.verified.receipt`. Keep the packet and result
indices. The source receipt alone cannot identify a Rust invocation.

* `h.checked` retains the same engine-linked binding, production
  translation, F0020 validation, F0029 producer, ordered inventory and
  original rows. `h.accepted` proves #581's own receipt check succeeds.
  `h.source` gives the finite source claim or the replay, engine diagnosis
  and source reading of the failure. For a fixed packet and receipt,
  `h.result_eq` rules out a different result summary.
* **Effects generation** can use the recorded state, `Links.translated`
  and `Tr.accept_iff` on `Links.accepted` for the selected graph.
  `Links.restrictions` proves the recorded effects table is empty.
  A generated plain model needs its own evidence. Transferring its
  result to an effectful input requires a separate correspondence proof.
* **#576** can also import [RustSearchReading](../../formal/experimental/f0029/RustSearchReading.lean).
  `h.production` gives `ElabSafe` or `ElabUnsafe` on the selected graph
  and model only. A family consumer must identify its exact anchor,
  including options and ordered requests. Every positive size still
  needs the family theorem. A mutant needs its own replay.

## Statement and axiom checks

The [statement gate](../../formal/experimental/f0029/RustSearchStatements.lean)
requires an unconditional `Established` theorem on the exact quotation.
It instantiates both production and source readings on a single receipt.
For each audited endpoint it follows declaration types, definitions,
constructors and reduction rules, skipping theorem proof bodies. The
gate checks the [module inventory](../../ci/experimental/f0029/statements.json)
of each of eight statements separately. The common set includes
`Pipeline.Fx` and `Pipeline.Layout` through the production definitions.
The proof-specific `InstanceRust*` and `Family*` modules are absent.
A change to the inventory requires review. The source pins also catch
edits inside a module. This local check does not discharge the wider
[#577](https://github.com/vrai-lang/vrai/issues/577) premise review.

Proof dependencies are checked separately. The packet verifier and
downstream audits allow only `propext`, `Classical.choice` and `Quot.sound`.
The gate checks the three-state closure and the five-state replay,
including the occurrence and slot. It rejects a changed count, a changed
occurrence, a changed slot and proof-only substitution. The executable
probes include 39 source receipt mutations. A swapped selection is
rejected even on the same graph. Compiling the second packet against the
first proof must fail at kernel equality and the axiom check. An unrelated
compiler or resource failure cannot satisfy that control.

## Fixture boundary

The original #581 firewall covered the staged sources only. At
`78cf29791` the Rust consumer also loaded a Lost Update fixture through
`CertifiedRun.Request`, `Pipeline.Witness` and `Pipeline.WitnessInput`.
The IR path via `Cert.Spock` imported the `SpockIR` umbrella, including
`SpockIR.SymExample`. Those builds cannot establish fixture independence.

[`Pipeline.WitnessCore`](../../formal/Pipeline/Pipeline/WitnessCore.lean)
now contains the unchanged `clean`, `replayNamedInvC` and
`replayNamedInvC_sound`. The Lost Update adapter imports this core.
`CertifiedRun.Request` imports only the core for named replay.
`Cert.Spock` imports the general IR modules directly.

The [consumer firewall](../../formal/experimental/f0029/rust_imports.py)
walks every project import from `RustSearchQuote`, including shared
parents. It requires exact agreement with the [239-module inventory](../../formal/experimental/f0029/rust-search.modules).
Only `Init`, `Lean` and `Std` are treated as toolchain libraries.
`RustSearchProbes` and `SemCorrupt` are allowed separately for controls
and the import audit. Neither is available to the verifier.
The source test plants a Lost Update import in `CertifiedRun.Request` in
memory and requires rejection at that edge. The [compiled audit](../../formal/experimental/f0029/RustSearchImportAudit.lean)
reads Lean's loaded import graph and compares every project edge with
the source graph for the control environment. This detects stale
parents with different imports. It does not attest to the bytes or
semantics of a cached module with unchanged imports. The final proof
adds a [separate inventory](../../formal/experimental/f0029/rust-proof.modules)
of 81 project modules to the 239 generic modules. A second compiled
audit starts at `RustSearchVerify` and checks this entire closure.
The 320 modules exclude both probes and the proof audit itself.

## Exact #581 fixture

The packet graph has entry `lost_update.spock`. The pinned #581 graph
has entry `specs/lost_update.spock` and a different root. The production
checker stores the path in a source unit. We check the latter graph
directly, without assuming path independence.

1. [Fixture staging](../../formal/experimental/f0029/rust_fixture.py)
   reuses the production checker derivation for both selectors.
   It specializes the graph and selector in private copies of
   `RustSearchFront` (the checker part through `Residual.accepts`),
   `InstanceRustInit` and `InstanceRustGraph`. Ten more modules are
   reused verbatim. The finite reader independently quotes the input.
   `sameInput` checks equality to `SourceSem.Fixtures.lostUpdate` and
   the exact selection. For each, `accepted r` proves checker success
   for either recording flag.
2. Applying `accepted false` discharges the remaining plain checker
   premise in #581's `one_proc_claim` and `two_procs_reported`.
   [One process](../../formal/experimental/f0029/RustSearchFixtureOne.lean)
   proves the finite claim and binding agreement.
   [Two processes](../../formal/experimental/f0029/RustSearchFixtureTwo.lean)
   proves the finite violation, agreement with the engine diagnosis,
   binding agreement and the mapping of physical slot zero to the
   written invariant occurrence. The trace and bindings are #581's
   fixture values. This test has no Rust packet or issuance authority.
