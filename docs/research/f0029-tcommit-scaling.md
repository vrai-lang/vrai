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
