# Gate F0 scratch for #557

The generic induction step is feasible at frozen B0 `cd26ecc94`. `F0.safe`
in `F0Induction` uses the supplied successful load equation and induction on
`SourceSem.Reachable`. Start inclusion and step preservation establish the
invariant, then the clean diagnosis discharges the existing `SourceSem.Safe`
goal. The proof imports only `SemSystem`. There are no pipeline, IR or
translation dependencies.

## What the example establishes

`F0Graph` builds synthetic Surface trees with node labels for spans. The same
plain graphs go to the ordinary checker and source semantics. The tested
behavior is a single signed Int field starting at 0. At 2, reset to 0.
Otherwise add 2. The two encodings use inline branches or calls to the
actions `reset` and `advance`. Separate predicates request `x ≥ 0`, `x ≤ 2`
and `x ≠ 1`. Deadlock checking is enabled.

* `F0Scalar` splits the handwritten scalar invariant into the two allowed
  values and proves all premises using the actual loaded context. It has
  no dependency on finite checking. `F0Controls` independently checks
  `SourceSem.checkSafe` on [0, 2] and verifies identical ordered candidates
  and fault flags at both reachable states.
* Changing reset to add the signed 64-bit maximum causes a real step fault
  at 2 with all predicates true. For both encodings, `checkSafe` rejects
  the cover and `checkViolation` accepts the 0 → 2 trace for that fault.
* Omitting the third request leaves **induction unresolved**. The clean
  state 1 steps to 3, where physical slot 1 fails. Both inputs refute
  preservation, prove 1 unreachable and reject the purported 1 → 3 trace.

The example is self-inductive. The third predicate is an ordinary invariant
request. The frozen `SourceSem.keys` in `SemFrame` omits `inductive`.
#557 remains open for
reading user strengthening separately, generating and discharging obligations
without handwritten cases, and reporting unresolved obligations through a
driver. This probe changes no production code, receipt, trust or issuance path.
It tests neither parser correspondence nor an installed provider.

## Ordinary checking

`F0Ordinary` exercises `Surface.Check.checkModel` with recording off on all
six trees and proves acceptance on the two positives. Only the inline
state meets `B0V1Plain.noCalls`'s empty-reference premise. For helpers,
`refs` and `stepped` both map `State::next` to [`State::reset`, `State::advance`].
The helpers are leaves. Two worklist pops and the final empty check suffice.
The separate ordinary proof uses unchanged `B1Feas.worklist` from `B1Work`
at `b77330cc7`, establishing `Clear` by splitting on the actual insertion
key with string hashing opaque. This removes the empty-map obstacle for
this bounded acyclic example only.

## Reproduction

Use this directory's `probe out lane lean` recipe with a fresh absolute
output directory under `/private/tmp`, the absolute delivery-v2
`lane_lean.py` path and stock elan Lean 4.37.0. The checkout needs the
`b77330cc7` object from `origin/codex/b1-feasibility` for the separate
ordinary measurement. Only that module comes from B1. The `stage` recipe
prepares the same serial plan for environments requiring direct guard
invocations.

## One cold scratch run

The staged plan ran serially through direct guard invocations, one worker
per process. The 21 project modules (six scratch, fourteen from B0, one
from B1) took 62.209 s in summed guard wall time with a maximum process
peak of 868.7 MiB. All eleven axiom reports contained only `propext`,
`Classical.choice` and `Quot.sound`.

Counts include the named root. Dependencies exclude the root. Import edges
count explicit project imports. The union has 26 edges after deduplication.
The ordinary closure also names two stock library modules across four
imports. No closure contains `Pipeline.*`, `TypedTLA.*` or `SpockIR.*`.

| Root | Modules | Dependencies | Edges | Guard wall | Lean type checking | Peak MiB |
|---|---:|---:|---:|---:|---:|---:|
| F0Induction | 8 | 7 | 7 | 0.218 s | 0.323 ms | 239.3 |
| F0Scalar | 11 | 10 | 12 | 0.861 s | 457 ms | 282.0 |
| F0Controls | 12 | 11 | 13 | 0.923 s | 650 ms | 298.0 |
| F0Ordinary | 9 | 8 | 11 | 14.019 s | 2.83 s | 868.7 |

Root times exclude building dependencies. The profiler's `type checking`
counter measures kernel declaration checks including submission overhead.
The positive theorem measurements below pair synchronous command wall
(`#time`, including elaboration) with the sum of separately logged kernel
checks above the 15 ms profiler threshold. Small checks remain in the
module totals. Inline ran first in each module, so shared elaborator warmup
can affect the comparison.

| Positive proof | Inline command / kernel | Methods command / kernel |
|---|---:|---:|
| Induction | 301 / 209.3 ms | 320 / 242.5 ms |
| Finite cross-check | 67 / 65.0 ms | 72 / 70.7 ms |
| Ordinary acceptance | 5.685 / 1.38 s | 2.991 / 1.38 s |
