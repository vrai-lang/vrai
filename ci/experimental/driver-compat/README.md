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
