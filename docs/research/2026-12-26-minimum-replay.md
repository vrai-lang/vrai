# Kernel cost of binding a minimum, 26 December 2026

The automatic proposal for `crdt::mc` now passes the [600 CPU-second proof budget](https://github.com/vrai-lang/vrai/pull/868).
The CLI already had a [projected proof via the declared invariants](2026-12-26-replay-cost.md#source-runs-under-the-hosted-cap). Both routes prove constrained safety,
omitting convergence and fairness. **No new model verdict or automatic proof credit.**

## Where the work went

The reduction binds the least of nine integer expressions. With the old right-to-left fold,
every comparison with an unknown result could copy the remaining action into both branches.
In a Linux timing probe on group 22, parts [0, 6), the full step check took 8.34 CPU s.
Even with the successor check replaced by a constant in the probe, 5.26 CPU s remained.
On a separate eight-timer model the fold produced 128 copies of the update. One case per
possible minimum produced eight. The certificate shrank from 66,318 to 2,852 bytes.

The [binding rule](../../formal/experimental/f0/frontend/v11_sym/README.md#binding-the-minimum-of-a-set)
checks every candidate with all its upper bounds local to that child. It can cover ties more
than once. Existing comparison certificates can still be replayed. The general proof audit does not
classify the new case tree.

## Measurements

On the Mac, the base was `c49123506`. The baseline ran the proposal attempt of `cli/check.py` in
isolation. The patched run used the built CLI and the hosted row settings. Both used the hosted
memory cap. The charged proof time includes proposal preparation, the writer and replay.
Discovery and audit are separate. In-flight jobs can take the measured total past the cutoff.

| Automatic proposal for `crdt::mc` | Base | Patched |
| --- | ---: | ---: |
| Certificate bytes | 3,897,364 | 484,084 |
| Action comparison splits | 26,393 | 4,910 |
| Step returns | 1,452 | 351 |
| Step pieces | 465 | 69 |
| Replay CPU s | 593.49 | 231.75 |
| Charged proof CPU s | 611.98 | 234.17 |
| Replay processes | 262 | 74 |
| Peak replay MB | 976 | 1,141 |
| Audit | not reached | 1.65 CPU s |

The `hint` value, including its 15 facts, was identical. Only `step` and `stepParts` changed
in the certificate. The archived input graph for the baseline had an extra parameter name field
in a fairness closure. I reran the base proposer on the current graph on Linux. Both its source
and candidate graphs matched the patched run and the certificate was byte-identical to the
one replayed on the Mac (`1bbbea9a2f0caab280601039bc61b7a8fa1d29ce4a335ef43453fcc445d70723`).

Separately, the source's declared invariants alone produced a projected receipt on Linux
with 36 step pieces, 99.63 replay CPU s and 1.46 audit CPU s.

The base's separate ledger comparison stopped at `a symbolic proof that no ledger has`. The ordinary Rust check returned `ok` on 25,000 distinct states. This comparison supplies no proof credit.

## Other failures

The safety certificate for `ewd998::six` generated with [PR 971](https://github.com/vrai-lang/vrai/pull/971)
had 364 step pieces and 73 action comparison splits. On group 1, parts [2, 6), a Linux probe
took 4.27 CPU s for the step and 0.27 with successor checks omitted. This measures one piece,
excluding ranking. That declared route has a 1,800 CPU-second attempt budget. Neither it nor
`bcast_byz::four` binds a minimum this way. Neither timing probe is a verification result.

## Checks

The `v11_sym` controls passed 398 cases. The two upper-bound checks failed on the base and
passed with this change. Six controls reject a strict bound, missing or extra branches, an
empty set, a fault in the final element and insufficient fuel. The CLI `minimum_binding` group
proved the timer invariant and the kernel rejected reusing the proof with an update that
takes a timer below zero. The symbolic coverage guard passed on Linux. The unsigned review
index matched all 16 statements. The Lean changes also passed the 414 symbolic controls in a combined
tree with `5cf7b7f04`.
