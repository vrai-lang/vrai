# Where the CPU time of a symbolic proof goes

Tools and measurements for `ewd998::six` of [`open.tsv`](../open.tsv), which was listed there because it took more than
1,800 CPU seconds. Its row now has `piece=1500`, at which it is proved and audited under that on hosted runners (below).

Nothing here is part of a proof. `replay.py` runs the proof and audit of `../prove.py` with other options for the
certificate writer, and `profile.py` reads its output or the artifacts of a hosted run. See the `justfile`.

## Known invariants on one machine

`just hosted <branch> cost` in the directory above replays every case of `bench.tsv` in one job, one process at a time, and leaves
`work/bench.tsv` in the artifact `f0-result-cost`: predicates, pieces, leaves, CPU seconds by kind of module and peak memory.
`just bench` here does the same with a build at hand. Run it before and after a change to the checker or the writer. Runners differ, so
compare the cases of one run, or runs that name the same CPU in `runner.txt`.

**It is an assisted benchmark.** A person or the search of `../synthesis` supplied every invariant, so none of it is automatic
coverage. The shapes: a learned and a hand-written invariant for the same claim, numbers, sets, a quorum, a queue and a refinement map.

## Baseline

Hosted runs of `ewd998::six` with `piece=450`, which the row had before:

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

These projections were low: `six` at 1,500 took 1,676 and 1,762 CPU s hosted. Use them to rank settings, not to
forecast a hosted figure.

Whole proofs of smaller models of the same file, with `audit_roots=1`:

| Model | `piece=600`, CPU s and peak MB | `piece=1500` |
|---|---|---|
| `ewd998::small` | 41.1, 1,570 | 34.1, 2,425 |
| `ewd998::four` | 129.4, 1,777 | 109.1, 3,037 |

## Hosted at `piece=1500`

The two runs at 1,500 are of `3829c3409`: `067fa58eb` with only `piece=450` changed to `piece=1500` for `six` in
`../open.tsv`.

| | `piece=450` | `piece=1500` | `piece=1500` again |
|---|---|---|---|
| Run | 51706334418 | 51728775187 | 51730904615 |
| Proof and audit | passed | passed | passed |
| CPU s | 2,301.1 | 1,761.7 | 1,675.7 |
| Wall s: prepare, slowest share, assembly | 758 | 527 | 511 |
| Peak MB of a process | 2,080 | 4,886 | 4,886 |
| CPU of the assembly job's runner | EPYC 7763 | EPYC 9V45 | Xeon 6975P-C |

The claim and its scope are those of the row, the audit found the axioms `propext`, `Classical.choice` and
`Quot.sound`, and no receipt was used. The whole workflow took about 15 and a half minutes.

Peak MB of each kind of process at 1,500 (run 51728775187):

| Step | Own | Frame | Loaded | Proof | Data | Start | ProofAudit | Begun | Writer |
|---|---|---|---|---|---|---|---|---|---|
| 4,755 | 4,886 | 1,721 | 1,404 | 1,080 | 906 | 853 | 766 | 683 | 93 |

36 of the 45 Lean processes went over 2,000 MB, and none reached the 8,000 MB cap.

What to keep in mind:

- **The margin is 38 and 124 CPU s.** GitHub gave these runs different CPUs, and nothing records which the piece jobs
  had. No run at 1,500 is known to have checked its pieces on the slowest of them, and part of the fall from 2,301 may be
  hardware.
- **It trades memory for time.** The peak goes from 2.1 GB to 4.9 GB, under the 8,000 MB cap.

## Tried or not tried

- A writer that proves the invariants of excluded states part by part before it tries a case tree: 549,030 nodes
  for `inv` became 533,025. Not worth a change.
- Not tried: deriving those invariants from the predicates of the hint, so that `inv` is not proved again in each
  excluded state. It aims at the 82% and keeps theorems small, but it changes the checker (`SymStart`, `SymInduct`)
  and needs a soundness proof.
- `boulanger::three_procs` was not looked at.
