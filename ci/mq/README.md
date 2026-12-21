# Experimental shared Lean objects

This is a branch-only cost and equivalence trial. The stock cold
installation and verification remain authoritative. Nothing in Gate or
strict acceptance consumes these artifacts. Adoption is a separate
decision for Josh.

## Result

[All comparisons passed](https://github.com/vrai-lang/vrai/actions/runs/50705833885/job/156476312065).
Warm finished 11m41s earlier through aggregation. **No merge-time savings
were demonstrated.** This branch run has no merge event. Gate does
not depend on the experiment. The
only required check is Gate's `required`. On [#612](https://github.com/vrai-lang/vrai/actions/runs/50699699271),
strict acceptance already finished at 19m07s, before
[required](https://github.com/vrai-lang/vrai/actions/runs/50699699370)
at 21m48s. Faster installation alone would have saved zero seconds on that PR.

| Measured interval | Cold | Warm |
| --- | ---: | ---: |
| [Build](https://github.com/vrai-lang/vrai/actions/runs/50705833885/job/156465005857) including setup and uploads | 20m16s | 9m53s |
| Last shard (9) | 11m41s | 10m19s |
| Aggregate job | 15s | 19s |
| Common workflow start through each aggregate | 32m18s | 20m37s |
| Sum of all 12 shard job durations | 46m31s | 48m37s |
| Total runner time per arm | 67m02s | 58m49s |

The build difference was 10m23s. An 82s difference on the last shard
and 4s longer warm aggregation account for the rest. Runner speed and
scheduling varied. One pair does not establish that reuse accelerated
verification. Both arms ran concurrently. The experiment took 32m55s
through its final log scan, after preparing the seed.

The paired workflow used 127m12s of runner time including 53s of controls,
13s of comparison and 15s of scanning. Adding the seed workflow brings the
total to **138m38s**. The warm arm used 8m13s less runner time, so one
seed plus one warm arm cost 3m13s more than a single cold arm. At the
observed rates a second matching use would recover the seed cost. This
assumes the seed already exists when needed. Waiting for a fresh producer
would also add its 11m35s wall time. The experiment keeps cold authoritative
and incurs the cost of both arms.

## Equivalence

The 297 object digests matched exactly. The SHA-256 of the canonical
inventory was `5b8f6b6824108e3cc04413557c7c998af4ad16a2d87f18eba0365b81392d52fe`.
The checker seal on the producer and both arms was
`71b03ec679921d5a719d45f5be521730e7764a5983dc2990f641f90deb20c812`.
Both aggregates agreed per identity on source, strict and Rust outcome,
verdict or absence, failing request, request statuses, process exit and
timeout. Timings, memory and diagnostic prose are outside the comparison.

| Cohort | Strict safe / violation | Unsupported | Load failure | Evidence failure | Ordinary Rust safe / violation / no verdict |
| --- | ---: | ---: | ---: | ---: | ---: |
| Current (294) | 1 / 1 | 275 | 7 | 10 | 200 / 72 / 22 |
| Pinned (264) | 1 / 1 | 173 | 82 | 7 | 123 / 51 / 90 |

Only four strict results carried verdicts. The 17 strict evidence failures
were identical in classification. Neither arm had installation failures
or invalid ordinary Rust evidence.

An independent byte comparison of the two receipt-checked archives found
328 of 329 installed files identical, including the exporter. The freshly
built `spock` executables differed. Cold had SHA-256 prefix `416ee81b` and
warm with `c24196ec`. Both embedded the measured Git revision. The target
directories (`strict/cold` and `strict/warm`) occur in the respective
binaries, but the ELF code sections also differ. The cause has not been
isolated. This run supports only the object, seal and observed result
comparisons. It does not establish reproducible Rust builds.

## What was compared

[Producer 50704454858](https://github.com/vrai-lang/vrai/actions/runs/50704454858)
ran at `11bb1e3ce0d4656ac71b0a9d1ccace0d6af3593c`.
[Paired run 50705833885](https://github.com/vrai-lang/vrai/actions/runs/50705833885)
ran both arms at `aafa09a9ad3193b0272ff3611c232a8615145bbc`, attempt 1,
on separate GitHub-hosted Ubuntu 24.04 x64 runners. The 12-slot plan on
this revision predates #612's shard weights. Both arms rebuilt Rust from
scratch, generated distinct receipts and archives, and ran all assigned
identities through both strict certification and ordinary Rust checking.

The warm job is an experiment with a specific pinned object set. Anyone
who can change this branch can change this code and its producer pin.
The pin is useful for reproducing a measurement within that boundary.
It confers no trust outside the experiment. There is no shared cache,
production publisher, write token, promotion path or change to required
checks.

The [seed workflow](../../.github/workflows/mq-seed.yml) runs the stock
staging code and uploads only 297 objects and a manifest. The warm job
checks GitHub's run, successful seed job, repository, branch, event,
workflow, commit, attempt, artifact ID and SHA-256 against
[the trial pin](trial.json) before use. It also requires the manifest
to identify the same producer. The input comparison covers the committed
formal tree, seed script and workflow, root attributes, setup recipe,
reviewed source closure, compiler tree, Python executable, resolved tool
paths, image version and architecture. The consumer reruns the firewall
and stages the sources locally, checks the ZIP digest and exact regular
file set, verifies each object hash and regenerates the checker seal.
Changes to the consumer itself require review. This prototype does not
attest the build environment or authenticate a production writer.

## Restore and controls

The [warm job](https://github.com/vrai-lang/vrai/actions/runs/50705833885/job/156465005781)
measured 15.460s from the following timed operations, excluding tool setup
and subsequent Rust builds.

| Operation | Seconds |
| --- | ---: |
| Producer and artifact lookup | 1.417 |
| Transfer of 182,727,317 bytes | 4.130 |
| Toolchain, input checks and source staging | 7.148 |
| ZIP validation, extraction and object hashes | 2.271 |
| Source recheck and local seal | 0.493 |

The last three operations are inside the 524.722s warm installation
timer. Adding just lookup and transfer gives 530.270s against 1,148.204s
cold. The producer compiled the modules in 625.156s. Its entire workflow
consumed 686 runner seconds including its log scan.

[Controls](https://github.com/vrai-lang/vrai/actions/runs/50705833885/job/156465005311)
rejected the wrong branch, the live comparison run presented as a producer,
an altered Lean library in a disposable copy, a changed staged Lean source
and a stale object. One deliberate missing-name lookup returned zero
artifacts in 0.231s. The measured warm lookup hit once. This gives no
estimate of the natural miss rate. A failed lookup or validation cannot
supply a warm result. Cold runs independently and stays authoritative.
There is no automatic fallback that would count a cold rebuild as warm.

## Reproduction and retention

Use the recipes in this directory. `just test` uses local Git, ZIP and
timing fixtures without running Lean or corpus models.
`just timings 50705833885` reads GitHub job timestamps with the CLI. It adds durations
of concurrent jobs for runner use and measures each arm from the common
workflow creation time through its own aggregate for elapsed time.
These durations use GitHub’s whole-second timestamps without per-job
billing rounding. GitHub reported that it ran some pinned Node 20 actions
on Node 24. The affected steps passed.

The [paired workflow](../../.github/workflows/mq-pair.yml) calls the
[same arm workflow](../../.github/workflows/mq-arm.yml) twice. Outputs
are scoped by arm and attempt. Installation archives expire after one day,
the seed after two, and reports after seven. A fresh trial requires a
fresh successful branch seed and a new explicit pin. Never substitute
the newest available artifact. A rerun with a different attempt cannot
reuse old shard evidence.
