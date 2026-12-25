# Where the CPU time of a symbolic proof goes

Tools and measurements for `ewd998::six` of [`open.tsv`](../open.tsv), which is open because it takes more than
1,800 CPU seconds. Nothing here is part of a proof. `replay.py` runs the proof and audit of `../prove.py` with other
options for the certificate writer, and `profile.py` reads its output or the artifacts of a hosted run. See the
`justfile`.

## Baseline

Hosted runs of `ewd998::six` with the row as it is (`piece=450`):

| Commit | Memory cap | Run | Result | CPU s | Peak MB |
|---|---|---|---|---|---|
| `b9fb236c0` | 2,000 | 51700751130 | open: single pieces reach the cap | stopped | - |
| `2feea61ee` | 8,000 | 51706334418 | safe and audited, within its constraint | 2,301 | 2,080 |

Of the 2,301: step pieces 2,055 (89%, 95 processes), certificate writer 178 (8%), everything else 68.

## The certificate

The certificate of the steps has 694,532 nodes. 82% of them prove the invariants of the model in states that
`ring_constraint` excludes, and `State::inv` alone is 79%. The predicates of the hint in states that are kept are 9%.

`piece` bounds two things in `SymHint`. It is the weight at which a certificate is cut into theorems, and `light` in
`landing` splits a leaf whose reasons weigh more, then proves them again in each case. The reasons for `inv` in an
excluded state are heavy, so at 450 there are 480 excluded leaves (235 kept), and at 1,500 there are 90 (55 kept).

## Other piece sizes

On an Apple silicon Mac, with `SAMPLE`. **These are projections from a few modules, and nothing was proved.** Peaks
are of the sampled modules only, so the true peak may be higher.

| `piece` | Step certificate, nodes | Excluded leaves | Projected CPU s | Peak MB |
|---|---|---|---|---|
| 1,000 | 349,139 | 160 | 1,750 (6 modules) | 3,707 |
| 1,500 | 279,404 | 90 | 1,253 (6), 1,002 (12) | 4,730 |
| 2,000 | 271,163 | 80 | 1,362 (6) | 5,374 |
| 4,000 | 248,858 | 60 | none: a piece alone reaches 8,000 MB | 8,000 |

Four step modules of the baseline run took 16.8 to 31.6 CPU s on this Mac and 17.4 to 33.3 hosted. Hosted was 1.0 to
1.3 times this Mac. The two samples at 1,500 differ by a quarter, so read them as "about 1,000 to 1,600 hosted".

Whole proofs of smaller models of the same file, with `audit_roots=1`:

| Model | `piece=600`, CPU s and peak MB | `piece=1500` |
|---|---|---|
| `ewd998::small` | 41.1, 1,570 | 34.1, 2,425 |
| `ewd998::four` | 129.4, 1,777 | 109.1, 3,037 |

## What would change, and is not changed here

In `../open.tsv`, `piece=450` to `piece=1500` for `ewd998::six`. That file is outside this directory.

- There is no whole proof of `six` at 1,500 and no hosted run of it. `just hosted` runs rows of `targets.tsv` and
  `open.tsv` only, so measuring it needs a branch with that change.
- It trades memory for time. The sampled processes reach 4.7 GB against 2.1 GB, which is under the 8,000 MB cap and
  over the 2 GB that `../README.md` gives as the limit for a process. How much of that is several theorems sharing a
  process is not measured.

## Tried or not tried

- A writer that proves the invariants of excluded states part by part before it tries a case tree: 549,030 nodes
  for `inv` became 533,025. Not worth a change.
- Not tried: deriving those invariants from the predicates of the hint, so that `inv` is not proved again in each
  excluded state. It aims at the 82% and keeps theorems small, but it changes the checker (`SymStart`, `SymInduct`)
  and needs a soundness proof.
- `boulanger::three_procs` was not looked at.
