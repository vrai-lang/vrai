# #553 memory measurements for the tcommit receipt

## Checkpoints 1 to 3, baseline at PR 592 head `76dbf07fb`

The executed IR and independent source checks each exceed the 3 GiB
engineering target in isolation. The negative controls account for little
of the peak. Removing either control would lose evidence.

The packet is the 34-state transaction commit capture from
[the first experiment](f0029-rust-consumer.md#additional-experimental-packet-tcommitthree_rms),
SHA-256 `0a47774f8bc6d7435f63e2833e4c7fa5b60dd8a7645ad8ecef4818b7d97b7a8f`.
The `b3-row-stage packet sha out` recipe in [b3.just](../../formal/experimental/f0029/b3.just)
checks its digest, selection and count and stages a fresh directory.
Compile `shared.list` from `src` into `modules`, then `probes.list` from
`probes` in order, one stock Lean process per entry. Use the same toolchain
and flags as the installer and checker. These diagnostic modules are
outside the installation. None supplies a claim or a proof to the issuer.

Measured serially on the Mac with guarded stock Lean 4.37.0, one worker,
16 GiB per process, load below 14 at admission. Reused 323 shared objects
after checking their sources byte for byte. Each row includes process
startup, elaboration and kernel checking. Each isolated obligation repeats
the same packet and candidate quotation. The seven positive subchecks
also repeat observation, scope, IR loading, F0020, typing, initialization,
slot agreement and cover shape. The times and peaks overlap. Do not sum
them or treat a difference in RSS as precise attribution.

| Probe | Obligation | Wall seconds | Peak RSS MiB |
| --- | --- | ---: | ---: |
| RustSearchReadiness | Executable proposal | 1.34 | 995 |
| RustSearchKernel | Installed row theorem and both controls | 20.47 | 7,401 |
| CostPositive | Exact `checked` theorem alone | 18.55 | 7,396 |
| CostSetup | Shared premises through cover shape | 2.12 | 1,416 |
| CostIr | `CertifiedRun.cover` | 11.35 | 4,343 |
| CostGraph | IR initialization and admitted graph edges | 7.61 | 3,156 |
| CostRows | IR safety checks on all raw expansions | 5.74 | 2,617 |
| CostTree | Core conversion, ordering and tree equality | 2.06 | 1,451 |
| CostCore | Tree plus F0029 `Finite.accepts` | 3.84 | 2,221 |
| CostSource | Source conversion and `SourceSem.checkSafe` | 6.47 | 3,654 |
| CostMissing | Remove row 1 and repair the count | 2.17 | 1,467 |
| CostPredicates | Strip the candidate invariant list | 1.57 | 1,194 |

For checkpoints 4 to 6, split the admitted IR node scan and raw IR
row scan using the suffix decomposition from `7e5c25050`. Use the
original source split on the independent rows. Check initial states
separately, retain the whole cover for successor lookup, and require
the complete residual suffix. Keep the F0029 tree check whole if it
still fits. Reassemble the same `Components` proposition before testing
issuance. A smaller peak in an isolated subcheck alone is insufficient.

## Checkpoints 4 to 6, reassembled proof

The 34-state row proof is below the target. The installation still uses
the baseline at this checkpoint. The diagnostic `CostChunked` stages the
same quotation, `Components` statement, refusal controls, axiom checks
and result projection. The original `validateRows` returns the evidence.
Its success follows from separate kernel proofs of its actual checks,
including exact tree order and the whole F0029 closure. Load uniqueness
identifies the IR used in the scans with the IR checked against the
candidate by F0020.

[`RustSearchChunks`](../../formal/experimental/f0029/RustSearchChunks.lean)
adapts `SemChunks` and `ChunkPlan` from `7e5c25050`. The source starts
and per-row predicate reconstruct `SourceSem.checkSafe`. A single
`List.all` split proves the suffix rule for that predicate, the IR
graph node predicate and the raw IR row predicate. The plan charges
8 units per state plus one per source successor, with budget 112.
This gives widths 9, 10, 11, 4 on this packet. The last proof always
checks the entire suffix, regardless of the proposed last width.
Each successor lookup retains its original full cover. No property
of the planner, including its estimate of work, is assumed.

| Probe, same packet and 323 shared parents | Wall seconds | Peak RSS MiB |
| --- | ---: | ---: |
| RustSearchChunks, reusable module | 0.65 | 973 |
| CostChunked, first | 18.04 | 2,173 |
| RustSearchKernel, baseline repeat | 19.10 | 7,400 |
| CostChunked, repeat | 17.75 | 2,172 |
| CostBoundary, separate controls | 6.96 | 2,545 |

The repeat saved 71% of peak RSS. No time penalty was observed in this
pair. The timings do not establish a general speedup. All three row
reports matched byte for byte (SHA-256
`29d89ec764bf16a64b90213840438791543de8bed0682e42506ebab04f661601`).
The only reported axioms were `propext`, `Classical.choice` and
`Quot.sound`. `CostBoundary` proves that checking only against the
first nine rows rejects a real outgoing edge, and that removing the
last row leaves that prefix valid but fails in the suffix. It also
exercises empty and undersized schedules.

Proceed to the installed path. Keep the replay proof and the
`Run.verified` gate, validate the additional compiled import, and
measure the whole issuance before claiming the target there.

## Checkpoints 7 to 9, checker integration

The installed checker sources now use the split proof for `.closure`.
The `.invariant` branch retains `confirms_sound`. Both paths use the
same `checkInputs` and `validateRows` definitions. The executable
search, packet decoder, F0020, independent semantics, endpoint
statements and `Run.verified` are unchanged.

The installer builds 324 shared modules. `RustSearchChunks` depends on
`RustSearch` and Lean's tactic library. It enters the row proof and
both production proof plans, outside the executable readiness pass.
The updated source pins and compiled import comparisons require this
module. The 132 build-free controls passed both normally and under
Python `-OO`. They include substitution of the chunk module source
and omission from the row and downstream import records. The installed
test also removes the compiled module from a copy of the installation.

Guarded stock Lean checked the row endpoint, both refusal theorems and
the compiled imports on three retained Rust observations. The row reports
matched their executable proposals byte for byte for 34 and 3 closure
entries and the five-state `State::no_lost_update` replay (occurrence 0,
slot 0). These functional checks used the 323 unchanged parents after
source comparison and a fresh build of the new module. They do not
issue a receipt.

In the current `b3-row-stage` recipe, `CostMonolithic` runs the old
whole decision on the same preflight, `RustSearchKernel` runs the
installed row code, and `CostBoundary` runs the separate suffix tests.
The monolithic comparison and boundary probes remain outside the
installation.

## Checkpoints 10 to 12, guarded replay at `69f15a5f3`

The complete transaction proof stayed below 3 GiB. The row check
remained the largest process. This is a measurement on two fixed
34-state observations, not a memory bound on larger packets.

On the original packet, all 14 processes in the updated probe list
passed. The whole decision used 7,403 MiB and 16.12 s. The installed
row source used 2,171 MiB and 15.73 s. The row summaries retained
the digest above. The separate boundary controls used 2,525 MiB
and 6.00 s. The paired result supports a lower peak with similar
wall time. No source, IR or F0029 obligation was removed.

For a second measurement, we rebuilt the input-dependent proof from an
empty packet directory on the retained Rust capture with SHA-256
`1cac0cad155076de4b7a2f0cd1187778812ea6aabdde774f783563cd31b6cb75`.
The following rows use the installed staging order, shared parents
available, and sum wall time across sequential guarded Lean processes.
The measurements here and in the preceding paragraph admitted each
process with all three load averages below 14. RSS is the highest
single-process reading in each group, rounded up to MiB.

| Proof phase | Modules | Wall seconds | Peak RSS MiB |
| --- | ---: | ---: | ---: |
| Executable readiness | 1 | 0.59 | 994 |
| Kernel rows and refusal controls | 1 | 15.93 | 2,172 |
| Production checker, translation and alignment | 39 | 69.55 | 1,672 |
| Final `Run.verified` | 1 | 0.73 | 1,033 |
| Through the issuance theorem | 42 | 86.80 | 2,172 |
| Separate receipt and statement tests | 2 | 3.64 | 1,096 |

The Lost Update safety and violation packets also passed their full
23-module plans. For all three packets the executable, row, frontend
and final reports were byte-identical within each run. The compiled
imports and endpoint axiom audits passed. `Run.verified` used only
`propext`, `Classical.choice` and `Quot.sound`. The downstream proofs
derived the engine-linked receipt, production and source readings,
and passed the eight statement checks per packet. The generic compiled
firewall checked 241 modules including the two probes.

The controls rejected both missing successors with repaired counts,
the changed occurrence, wrong family selection and 39 source receipt
mutations. The different-selector proof passed. Substituting the
two-process packet against the one-process derivation failed the
kernel equality and axiom audit. None of these guarded runs wrote
a claim.

The [fresh installation gate](f0029-rust-capture.md#install-and-check)
is separate. It checks the Rust parent, the sealed CLI, 25 installation
damage cases and a second invocation with a different nonce and receipt.
Those installed wall times and peaks cannot be inferred from the
guarded proof measurements.

### Integration with the specialization fixes

The landing starts at PR 589 (`26314a8c1`), merges PR 592
(`76dbf07fb`) and then the scaling proof (`ee5f061bf`). Relative to
the scaling proof, only `src/Surface/Check/Expr.lean` changed among
the 391 sealed inputs. The aggregate pin is now
`8bfedda0aee8442f1f4f2241936e4ddab5d7927a07a5eaeb05e900aed9190c77`.
Substituting the previous checker alone reproduced the previous digest
and the installer rejected it. The build-free suite now includes a
checker substitution alongside the chunk substitution.

This preserves #550's `St.recordSuffix`. Ordinary suffixes use `tyAt`.
Specialized and synthetic bodies use the active specialization, unit
and span in `monoTy`, mark conflicting writes in `monoClash` and skip
the write without an active key. All 207 Lean inputs in the SI-05
plan match `5d5c8f651` byte for byte. The statement and its hypotheses
are unchanged. These source comparisons do not establish installed
receipt issuance or its memory cost.

## Graph-dependent production proofs

The 69.55 s production phase above divides into 44.02 s for the 32
modules ending at `FamilyAcceptedFull`, 20.01 s for plain acceptance
and 5.51 s for packet binding, alignment and assembly. These are sums
of per-process times from the same 34-state observation. Only the
first group is in scope for this experiment. The target is at least
35 s saved per repeated installed transaction, accounting separately
for construction, storage and the cold run.

### Checkpoints 1 to 4

The experimental [B3 recipes](../../formal/experimental/f0029/b3.just)
accept `b3-install out bundle` on an empty destination. The default
`plain` installation remains the comparison. The trusted builder
exports the unchanged `tcommit.spock` with the installation's own
exporter and selects `three_rms`. It keeps the entire graph, including
paths, spans, declarations and inventory. Object keys are sorted for
comparison. Array order and the UTF-8 selection are preserved.

The builder compiles the 32 production modules from reviewed sources
in an empty directory with only the newly built shared parents. A
separate Lean consumer checks the type and axioms of `acceptedAnchor`
and reports actual imports. The builder compares all 280 project
modules and their edges with the source closure. The CLI manifest
binds the graph, selection, exporter digest, import record and each
compiled object together with the checker, proof source pin, build
plan, shared objects, interpreter and Lean compiler. The seal is
embedded in the CLI after this build. The same trusted builder,
compiler, library and OS assumptions apply as in the
[installation contract](f0029-rust-capture.md#issuance-and-trust-boundary).

`b3-bundle-check out` checks the inventory, repeats the export and
removes the graph, selection, import record and root object from
separate copies. Each damaged copy must withhold evidence before
search. At checkpoint 4 the objects are outside the execution search
path. There is no writable cross-run cache.

The integration gate requires fresh kernel equality of the graph and
selection even on a match. A different supported graph must follow
the fresh proof path. Damage to a sealed installation is an evidence
failure. Keep the full plain pass, including both drains and recursion,
as well as the new capture, F0020, source and IR row checks, inventory
and `Run.verified` on every invocation.

### Checkpoints 5 to 8

Only `rust_search_check.py` changed among the 393 pinned builder
inputs since checkpoint 4. The aggregate digest is
`a0386df8e1cf8565a3667e46981829952f5fb2bedb9f6a4455a4c077717e09c7`.
The gate also fixes a missing script directory binding in
`rust_search_readiness.py`. That test harness is outside the seal.

The Rust parent still validates the complete installation against the
embedded seal before search and after verification. The verifier checks
the 36 bundle members against that manifest before comparing keys. It
stages private copies from those same bytes only on a complete graph
and selection match. The bundle directory never enters `LEAN_PATH`.
An ordinary installation or a supported graph change keeps the full
42-module schedule. Failed integrity checks cannot select that fallback.

| Fresh on each exact match | Modules | What is checked |
| --- | ---: | --- |
| `RustSearchReadiness`, `RustSearchKernel` | 2 | This search, F0020 and the actual IR, core and source rows |
| `RustSearchFront`, `RustSearchEdges`, `RustSearchSweep`, `RustSearchInventory` | 4 | Plain checker acceptance and inventory rules |
| `RustFamilyPacket`, `RustFamilyInventory`, `RustFamilyEstablished` | 3 | Kernel equality with the selected input, candidate, translation and alignment of requests |
| `RustSearchVerify` | 1 | `Run.verified` on the new packet and result |

An offline comparison against the retained 34-state run matched the
scheduled proof sources byte for byte, 10 fresh on a hit and 42 on
the plain path. Changing the selection or inventory independently
staged zero objects. The real exporter moved every span by one byte
after a leading newline, and the verifier scheduled all 39 production
inputs after the two row stages. Separate staging checks refused a
missing or changed member for each of 36 members on both a graph hit
and a miss. These checks used historical objects and reports. They
measure routing only. The [installed gate](f0029-rust-capture.md#install-and-check)
requires fresh kernel runs, both Lost Update outcomes, receipt audits,
repeat issuance and the shifted request before reporting savings.

### Checkpoints 9 to 12

Review exposed a test error at `748acdc1f`. Replacing
`FamilyAcceptedFull.olean` and rewriting both the manifest and its
sidecar let the standalone comparison stage altered bytes. Each
missing-file probe then credited the same unrelated CLI manifest
refusal. The installed CLI withheld certification. This was reproduced
and the corrected harness rejected the changed manifest before staging.

The [installed gate](../../formal/experimental/f0029/rust_search_readiness.py)
first exercises the original installation on a temporary copy with
deadlock enabled. In `Frozen::new`, `Checker::load` validates the CLI's
embedded pin and all members before `Inputs::load` can reject this
unsupported setting. Only that specific scope refusal permits the
harness to run installed Python. Each missing-file control requires
`ENOENT`. Each altered file must fail its own hash check and each
locally resealed copy must fail the embedded pin.

| Control | Required observation |
| --- | --- |
| Supported graph with all spans shifted | Fresh production proof, 34 states, both ends of the request shifted |
| Inventory or selection changed in isolation | No objects staged. A relabelled intact cover also fails packet validation |
| Two workers with both identity digests recomputed | Rust custody rejects the substitute. Lean readiness refuses the changed settings |
| Graph, selection, verifier script, source pin, family object or shared checker object replaced | Six substitutions and six resealed copies refused before search |
| Prior receipt on the same installation, graph, settings and selection | The Rust checker transport refuses the actual earlier claim, its digest alone and its nonce alone |

The [Rust control](../../spock/crates/spock/src/certified_strict/search/checker/tests.rs)
uses the first strict report and a new engine capture. Only the test
reply transport is substituted. It recomputes the reply hash so the
failure must reach the invocation identity comparison. The control
requires exit 150, a preserved engine result and no evidence or claim.

The [paired runner](../../formal/experimental/f0029/rust_family_pair.py)
builds `plain` and `bundle` sequentially with separate empty targets.
Each job requires all three load averages below 14 and at least 16 GiB
free disk at admission. First issuance runs plain then bundled. Repeat
issuance reverses this order. Each sample starts its own harness and
CLI. Cold means the first strict invocation on that installation. OS
file caches stay in place. The runner requires matching graphs, settings,
request keys and assumptions. The engine reports must agree on every
field except elapsed time. All four runs and receipt digests must be
distinct.

Report total build time, the builder's own bundle time, logical installed
and bundle bytes, first and repeat CLI wall time, child peak RSS and
build plus first issuance. The repeat target is plain minus bundled
wall time of at least 35,000 ms. RSS below 3 GiB is a separate target.
Neither threshold changes a verification result. One pair gives an
engineering observation on that host. Recomputing the comparison checks
retained logs, reports and manifests and does not issue another receipt.
