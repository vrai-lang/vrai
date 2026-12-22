# Driver compatibility, #522 Pillar 1

Scratch analysis only. No installer, receipt writer, admission change or
authorization to combine these trees. Use the local `justfile` here.
`inventory` reads Git objects from a checkout with the pinned history,
including the separate scale branch. It prints every differing path with
mode and full object ID in both merge bases and both tips. A dash means
absent. It verifies each path set against a direct diff, with rename and
copy detection off. This avoids treating a baseline fixture as a rename
into a Rust test.

## CP1. Select changes by provenance

| From | To | Added | Modified | Removed |
| --- | --- | ---: | ---: | ---: |
| 837f399fa (#608) | 2db55beb7 (main) | 156 | 63 | 0 |
| 837f399fa | cd26ecc94 (B0) | 175 | 44 | 0 |
| 21efaed4d (#553) | 2db55beb7 | 92 | 61 | 0 |
| 21efaed4d | cd26ecc94 | 111 | 46 | 0 |
| 2db55beb7 | cd26ecc94 | 102 | 65 | 83 |

Both tips contain both bases. The tips have 45 main-only and 41 B0-only
commits. Keep main as the foundation. **No removals selected.** The
following is a source selection for review, separate from compiled
dependency evidence. Module names below are in `formal/experimental/f0029`
unless qualified.

* **Structural provider.** Take the B0 modules reached from the staged
  [source plan](https://github.com/vrai-lang/vrai/blob/cd26ecc94/formal/experimental/f0029/rust_search_stage.py#L229-L278).
  The 19 local prerequisites are `B0` plus Actions, Admission, Assignments,
  Bounds, Catalog, Declarations, Evidence, Expressions, Facts, Frame, Input,
  Language, Layout, Origin, Projection, Requests, Resolve, Schedule and
  Source. The ten `B0V1` modules are Translation, Statement, Source, Plain,
  Packet, Inventory, Route, Select, Kernel and Audit. Stage the source
  import of RustSearchVerify. Keep Reading, Review, controls, freeze and
  differential tools outside issuance. Exclude the recording-based
  B0Guarantee, B0Complete and RustB0Established path from source evidence.
* **Split without losing main behavior.** Extract CertifiedRun.Transport
  and Order from Request and Driver. Preserve the full #608 traversal.
  Share RustSearchInputs, Validation and Quotation. Reconcile Packet,
  Quote, Readiness, Links, RustSearch, Kernel, Chunks and Verify by hand.
  Keep main's blocked-state IR proof, deadlock answer and row checks,
  mandatory inventory, slot offsets, scalar provider and receipt projections.
  Keep B0 source disabled-deadlock and zero-prefix restrictions. Recheck
  the ScopeClassify independent-record ordering change and ScopeCoverage
  proof for all six orders. This is an admission-sensitive difference.
* **Recording.** Retain main's instance, family and scalar proofs. Bring
  RustSearchProjection and RustRecordingEstablished for the corresponding
  grammar-excluded recording case. Require an independently checked
  exclusion for recording dispatch. Budget, decode, order or proof failure
  grants no other route. Keep the recording translator outside the
  structural import graph.
* **Parent and checker.** Adapt the issuer and process binding from
  `dade0d2a7`, the source plan from `2f16e827c`, the recording selection
  proof from `4a5850a04` and crossed controls through `cd26ecc94`.
  Integrate checker.rs, acceptance.rs, their tests, packet tests and
  the B0 safe, bad and swap fixtures. Preserve main's captured program,
  staged bytes, trace checks, enabled-through-bind containment, refusal-only
  refinements, deadlock seal and exact exit handling. Do not replace
  search.rs, input.rs, observe.rs, packet.rs, engine or report with older
  B0 copies. Retain main's hosted scoring, workflows and evidence.
* **Separate owners.** The evaluator lane owns streaming bind, shared
  manifests, pins, staging and top-level recipes. Reconcile the install,
  gate, schema, order and negative controls there only after review.
  No cherry-pick of aggregate hashes or historical review records.

### #553 retention

| Evidence | Present on both tips | Missing or conditional |
| --- | --- | --- |
| `69f15a5f3` via `21efaed4d` | Chunked closure scans, `certifyRows`, the 112 planning argument, transaction family proofs and row-cost probes | Main extends raw rows and kernel controls to deadlock. B0's `proposedPacket` projection must preserve those branches. |
| Empty and deleted evidence | Both have `emptyEvidence`, `missingEvidence`, `missingPredicates` and the transaction deletion control | B0's singleton fixture and `RustSingletonReceiptControls` are absent on main. Retain them as tests. |
| [CP12 overlay](https://github.com/vrai-lang/vrai/blob/c7180b38c/docs/research/f0029-scale.md#driver-integration-cp12) | Neither tip includes the overlay | 30 proof and 35 CI paths under their respective `experimental/scale` directories. Preserve indexed cover and uniqueness, decoder specialization, direct field lookup, independent IR/core/source blocks, quoted source columns, bounded parallel workers, mandatory joins and resource accounting as a separate port. |

The [two hosted trials](https://github.com/vrai-lang/vrai/actions/runs/50778952821/attempts/2)
used `dbf5c6588` against frozen B0, with 625 states, 66.869 and 86.639 s
verification, 6.100 and 6.115 GiB peak under 90 s / 7 GiB. No combined
performance inference. Preserve the guards, missing-block and substitution
controls. Scaling remains capped at CP12.

### Fresh review requirements

Josh's signature applies only to `cd26ecc94`. Rebuild the statement
inventory for each elaborated `Run.verified`, the exact source projection
`Run.sourceReading`, `Certifies` and its source/agreement consequences,
recording and deadlock receipts, policy, order and failure polarity.
Review definitions and bodies as well as membership hashes. Re-run the
compiled import and transitive constant/owner audit including theorem
bodies, legacy namespace exclusion on the structural path, copy controls
and axiom checks. Review the new transport, quotation, installer and
process boundary. Require fresh human statement and dependency sign-off,
clean installation and cross-provider negatives before activation.
The [frozen review packet](https://github.com/vrai-lang/vrai/blob/cd26ecc94/docs/research/f0029-b0-review.md)
describes the original evidence only.

## CP2. Wire compatibility matrix

Run the local `matrix` recipe for the typed Python fixtures. It uses the
same pinned Draft 2020-12 validator as the deadlock tests. Git supplies
both historical schemas and the two archived captures. No compiler,
installer, provider, live search or claim writer runs.

| Installation and expected result | Packet | Reply | Required contract in reply and process | Matching fixtures |
| --- | --- | --- | --- | ---: |
| Main, closure (0) or named invariant (12) | /1 | /1 | absent | 2 |
| Main, sealed deadlock replay (11) | /2 | /2 | absent | 1 |
| Frozen versioned B0, closure or invariant | /1 | /2 | `vrai.b0-source/1` | 2 |
| Frozen versioned recording, closure or invariant | /1 | /2 | `vrai.recording/1` | 2 |
| Combined proposal, structural closure or invariant | /3 | /3 | `vrai.b0-source/1` | 2 |
| Combined proposal, recording closure or invariant | /3 | /3 | `vrai.recording/1` | 2 |
| Combined proposal, sealed deadlock replay | /3 | /3 | `vrai.deadlock/1` (proposed) | 1 |

Numbers in parentheses are engine exits. A packet suffix follows
`vrai.rust-search` and a reply suffix follows `vrai.rust-search-claim`.
[Main checker.rs:173](https://github.com/vrai-lang/vrai/blob/2db55beb7/spock/crates/spock/src/certified_strict/search/checker.rs#L129-L177)
uses the result variant. The [frozen checker.rs:128](https://github.com/vrai-lang/vrai/blob/cd26ecc94/spock/crates/spock/src/certified_strict/search/checker.rs#L119-L155)
uses the sealed source profile. Its unversioned installation still uses
/1 replies. The [frozen input](https://github.com/vrai-lang/vrai/blob/cd26ecc94/spock/crates/spock/src/certified_strict/search/packet.rs#L124-L152)
stays /1 even for a versioned reply. A /1 packet can be byte-identical
across providers. The two /2 replies have incompatible payloads despite
their identical schema strings.

### Reservation and independent authority

Reserve **`vrai.rust-search/3` and `vrai.rust-search-claim/3`** here only.
Both require an explicit contract. The proposed schema in `matrix.py`
retains main's outcome shapes, origin, policy and mandatory checks.
The route comparison further restricts each result to its assigned
issuer. Old installations retain their exact old wire formats.
A name alone conveys no signature or authorization.

1. Fix the transport from the installation seal. Before consuming any
   candidate packet, use the retained source graph, selection, installed
   limits and invocation for one source preflight before launch. Bind that
   decision to the executed IR, mode, nonce and observed result to fix the
   expected issuer and polarity. Enforce existing capability restrictions
   and #608 independently. A positive B0 classification selects source.
   Only a positive grammar exclusion permits recording. Keep the sealed
   mandatory deadlock selection separate. Withhold on budget, ambiguity,
   unsupported policy, proof failure or any mismatch. Never try a second
   reader or provider.
2. Require matching requested, observed and applicable origin identities.
   The run field carries the parent's nonce. Check these copies independently
   of the reply run. Compare the complete staged packet against retained
   bytes, the reply input against their SHA-256 and the process digest
   against the exact reply bytes. Require the expected contract independently
   of agreement between the process and the claim.
3. Require full result equality including name, occurrence, physical slot
   and chronological trace length, or the exact cover count. Never convert
   a blocked state into a named violation or a failure into safety.

### Executed controls and pending integration

The 12 transport matches and 746 expected refusals each use exactly one
assigned reader. The suite crosses all 132 ordered pairs of distinct
fixtures. It also changes each schema independently, isolates the /2
reply collision, swaps contracts and process issuers separately and
together, and substitutes the packet, nonce copies, run, hashes, ordered
rows, result polarity, exits and counts. Recomputed hashes keep later
checks reachable. A wrong but mutually consistent issuer and reply can
pass schema, process agreement and digest checks. The independent
assignment rejects it. This last requirement strengthens the fixture
relative to the frozen parent's process comparison.

Both `matrix` and `matrix -OO` exercise 94 resealed reply regressions.
All 12 fixtures reject UTF-8 with a BOM and UTF-16 or UTF-32 with a BOM
or in either byte order without one. All five invariant fixtures reject
`-0` independently in `slot` and `occurrence`. The reader at `e4e77ae08`
accepted all 94 after the process digest was recomputed.

**Scope of the positives.** The /1 bytes come from the archived
`one_proc` and `two_procs` captures. Both contain binds and remain
withheld under #608. The deadlock shape uses a synthetic three-row
envelope, without a claim that the state is blocked. The /3 packets,
all reply values, process observations and prior route assignments
are fixtures. These tests demonstrate wire and custody discrimination
only. They establish no eligibility, production dispatch or certificate.

**Pending after reassessment.** Exercise genuine continuation-free
controls, the sealed halt replay and eligible source and recording
fixtures through the actual Rust types, sealed parent, provider processes
and Lean gate. Independently recompute the route in the kernel. Bind
schema, capture digest and issuer across quotation and second read,
then verify the process and exact bytes again. Challenge crossed compiled
packets, failed proofs and exhaustion with a real dispatch counter,
no retry and no receipt. Recheck #608 before dispatch and in each
proof, including the enabled handshake refusal. No installed zero-retry
or statement result is claimed.

## CP3 and CP4. Isolated dispatch probe

The candidate starts at `733ba0f74`. The three compatibility commits are
replayed as `6b13bd8b0`, `eb9d5ef8e` and `00b3cefaa`. No production
module imports [pillar.rs](../../../spock/crates/spock/src/certified_strict/search/packet/tests/pillar.rs).
The private host recipe links it only to a temporary export of the
existing capture tests. The parent retains its original `Captured`
throughout each exchange. Only the installation owner supplies binaries,
compiled libraries and the two independently recorded manifest digests.

Run `just live GUARDS BASE BASE_SEAL FROZEN FROZEN_SEAL` from this directory
in a clean candidate checkout with the pinned Git history. GUARDS contains
both fleet guards. BASE is the sealed `733ba0f74` installation with search
tools and halt replay, FROZEN the source-profile `cd26ecc94` installation.
Use absolute paths. The runner checks both file sets, hashes, source
profiles and Lean executable, then repeats the checks before PASS.
Each invocation uses a fresh temporary directory. The guarded single-crate
test and guarded Lean leaves run as siblings. Neither invokes the other.

1. In the temporary test export only, attach a write-once decision to
   `Frozen` after snapshot and seal verification. The parent serializes
   the retained graph value with sorted keys, selected model and ordered
   options. [Preflight](../../../formal/experimental/driver-compat/Preflight.lean)
   is pure. It uses the installed source classifier and limits. It receives
   no program and reads no source files. The launch environment and
   observer share the saved cover decision. Original and snapshot checks
   remain independent. The private probe manifest binds the selector and
   compiled modules to the installation seals before and after checks.
2. Compare execution, nonce, mode and IR digest before #608 and issuer
   assignment. Only independently sealed halt can take exit 11. Require
   positive grammar exclusion for recording. Stage /3 and repeat the
   production packet-bound order check. Compare all bytes before single-use
   dispatch. The [Lean adapter](../../../formal/experimental/driver-compat/Boundary.lean)
   requires an exact /3 envelope and assigned tag. It projects the typed
   payload into one preselected library's internal validator. It never
   probes a second schema. Each leaf checks order again. The structural
   leaf checks ordinary acceptance and evaluates B0 components. Recording
   rechecks exclusion and uses the frozen recording checker. Halt uses
   the foundation's blocked-state checker.
3. Compare the process exit, selected provider, proposal bytes and hash,
   input digest, schema, contract, invocation, model and full typed result.
   No receipt writer is linked. The host counts provider invocations
   separately from selector calls. Expect seven selector calls (six
   independent searches and a budget refusal before launch) and five
   provider attempts. The proof fault uses its own fresh capture.

| Required host observation | Provider attempts per trial |
| --- | ---: |
| B0 safe cover of two and B0 daylight failure at occurrence and slot 2 with two rows | 1 each |
| Grammar-excluded `continuation_free` cover of two and sealed `halt` replay of three | 1 each |
| /1, /2, opposite tag, all nonce copies replaced, or trailing byte | 0 each |
| Enabled handshake with bind, or frozen budget mutation (128 against 127) | 0 each |
| Extra false issuer equality after a real source proposal, rejected by Lean and then the parent | 1 |

**Evidence boundary.** These are required outcomes, pending a guarded
host run. The budget case mutates retained graph data before search,
as in the frozen trials. The failing equality tests process failure after
proposal, not a failed installed proof of the model. Resealed substitutions
on a returned proposal, including mutually consistent wrong process and
claim issuers, are parent-side checks with no additional launch.
`host-controls` tests only the filesystem exchange with a process double.
`matrix` and `matrix -OO` include fixture-only B1 reservations. The same
unfrozen /3 pair requires `contract` on both messages as an assertion.
Enabled safety requires a cover planned before search. A B1 exit 11
withholds with zero attempts. No live B1 provider is registered.

This exercises two separately built libraries. It cannot establish a
combined installation, the recording invariant slot prefix, compiled
quotation, kernel second read, receipt issuance or `Run.verified`. Those
require the installation owner's integration, including the selector
in the installed checker manifest, and fresh statement and
dependency review as above. Keep the #553 overlay separate. The
[early-fault benchmark](../../../docs/research/spockir-bind-order.md#cost-of-unobserved-branches)
measured Lean median CPU time increasing from 0.379 to 2.170 seconds
(+469.12% paired) for the repaired evaluator. No combined timing is inferred.

## Dec 27 reconciliation (#605, #522)

The local `reconciliation` recipe compares all ten pairs and prints 292
paths with modes and blob IDs. Columns are main after #598, evaluator,
probe, signed B0 and G9. Counts below describe snapshots in the direction
shown. Keep main's files even when absent upstream on B0.

| From | To | Added | Modified | Removed |
| --- | --- | ---: | ---: | ---: |
| 2db55beb7 | 733ba0f74 | 6 | 15 | 0 |
| 733ba0f74 | 48d1dc76c | 19 | 0 | 0 |
| 2db55beb7 | 48d1dc76c | 25 | 15 | 0 |
| 2db55beb7 | 3fc90fd99 | 108 | 65 | 83 |
| 48d1dc76c | cd26ecc94 | 102 | 76 | 108 |
| 48d1dc76c | 3fc90fd99 | 108 | 76 | 108 |
| cd26ecc94 | 3fc90fd99 | 6 | 0 | 0 |

A trial Git merge of 48d1dc76c and cd26ecc94 flags 19 content conflicts.
Resolve the following together with the cleanly merging dependencies in
CP1. Textual agreement alone cannot validate the two meanings of /2.

* Workflow and pins (`b3.yml`, `sources.sha256`), F0029 design,
  rust-capture, rust-consumer and rust-evidence schema.
* RustSearch, Kernel, Links, Readiness and ReceiptControls in Lean.
* rust_search check, negative, readiness, receipts and stage in Python.
* Rust search acceptance, checker and checker tests.

### Proposed single PR against 2db55beb7

1. Review 733ba0f74 with #608 retained. Keep the isolated probes through
   48d1dc76c as controls. The 8095ec1d0 compatibility directory already
   matches 00b3cefaa. No second deadlock or compatibility merge is needed.
   The first port adds the 24 frozen B0 modules reachable from B0V1Source,
   B0V1Plain and B0V1Route. They have no installed consumer yet. Ops should
   compile these roots against the candidate and run the sealed probe above.
2. Complete CP1 on this branch. Add B0V1Packet, Inventory, Kernel, Select
   and Audit with the shared validation and quotation split. Reconcile
   the recording exclusion, scope proofs and blocked-state path. Bind
   the /3 pair end to end in one experimental installation, with one
   issuer chosen before dispatch. Refresh manifests and controls together.
   Leave #602 and the separate scale overlay out of this diff.
3. Freeze the resulting head. Require independent integration review,
   clean guarded install, #608 on both paths, crossed packets, corruption,
   budget and admission controls, safe and violation replay, sealed halt,
   census and blind differential counts (including zero), and fresh hosted
   coverage. Recheck #553 behavior. Run the fresh review described above
   against this exact tree. Compare the alias-aware D1 audit (e14e88923)
   to G9, including all seven pins, 465 reproduced matches, eight diagnostics
   and three unreproduced matchers. G9 adds only comparison data and tools.
   Review differences before Josh signs the new statement and dependency
   packet. Recheck any changed candidate before a separately authorized
   merge. If the checkpoint fails, reassess before B1 advances.
