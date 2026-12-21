# Can strict acceptance reuse a checker build?

The 297 shared Lean objects are worth measuring in a separate experiment.
Keep [strict acceptance](hosted.md) cold. The current contract requires a
fresh installation and a cold cost measurement for each revision. Reusing
an entire install would also change the provenance of the CLI.

## What ran

| Hosted PR run | Build job | Cold B3 installation | Workflow |
| --- | ---: | ---: | ---: |
| [#610](https://github.com/vrai-lang/vrai/actions/runs/50690131412) | 14m49s | 826.412s | 27m01s |
| [#612](https://github.com/vrai-lang/vrai/actions/runs/50699699271) | 12m48s | 716.583s | 19m07s |

On #612 the build held all twelve shards. The last shard (3) took 5m38s,
aggregation took 20s and the log scan took 9s. Scheduling accounts for the
remaining 12s. The [separate Gate](https://github.com/vrai-lang/vrai/actions/runs/50699699370)
reached the required check in 21m48s. Faster strict acceptance would have
saved **zero time to required** on this PR.

The actual test merges were `f50f069e240be4056a8707ee9e1be1c09ba561dd`
and `cc8d28bdeec2b15c4b2ddff5a6e7c96e837510c3`. Their only tree difference
was the addition of `ci/baseline/hosted-times.json`, which feeds the shard
planner. The [#610 build log](https://github.com/vrai-lang/vrai/actions/runs/50690131412/job/156415226977)
and [#612 build log](https://github.com/vrai-lang/vrai/actions/runs/50699699271/job/156445474967)
both show Ubuntu 24.04 image 20261129.29.1 in step 1 and x86_64 Linux
toolchains (Lean 4.37.0 and rustc 1.97.1) in step 5. The receipts omit
the image and architecture. They agree on the reviewed sources, Lean and Python
binaries, checker seal (`71b03ec6…`) and exporter. The CLI differs
(`df28e9d2…` versus `8f7827c8…`). [build.rs](../../spock/crates/spock/build.rs)
embeds the checkout commit and dirty state in the CLI version. The build
record, archive and session also bind the revision. Never relabel them.

## Offline prototype

With both checkout commits available locally, use the recipes in this
directory. Supply absolute paths to the two attempt-1 receipt JSON files
and each build log's exact image, here `ubuntu-24.04-x64-20261129.29.1`.

* `just checker-probe BEFORE IMAGE_BEFORE AFTER IMAGE_AFTER` compares
  observations. A matching key with a different checker returns failure.
* `just checker-probe-test` exercises Git trees and malformed evidence.

The comparison hashes NUL-delimited Git records (paths, modes and object
IDs) under `formal`, `ci`, `.github`, the root justfile and attributes.
Only the regular non-executable shard weights are omitted there. This
covers the source resolver, generated-input recipes, toolchain selection,
workflow and build scripts conservatively. Rust sources and unrelated
trees are out of scope for this checker-only comparison. Changing those
inputs still requires fresh Rust compilation and verification. Extend the
key before letting the checker read any additional root.

Using the image argument from those logs, both observations gave
`df9c0e7c80b3d4ed3e3be5b0685b6d49dad5bd90bba142ae35a5590fd056fba5`.
This includes the image argument, receipt source pin, Lean and Python
hashes. The output seal is compared separately. Receipts and image arguments
are untrusted observations. The probe cannot authenticate producers, load
objects, write caches or affect a job decision. One matching pair gives
no reliable estimate of hit frequency.

## Potential savings per matching run

The strict receipts time installation as a whole. Two other hosted B3
jobs used the same staging code, recipe, toolchain file and reviewed source
pin on Ubuntu 26.04. The first two Cargo builds below are the exporter
and CLI. Later integration tests are excluded.

| Job | Shared Lean compile | Cargo builds | Lean share of those three stages |
| --- | ---: | ---: | ---: |
| [156275947006](https://github.com/vrai-lang/vrai/actions/runs/50645786908/job/156275947006) | 361.489s | 30.54s + 289s | 53.1% |
| [156279557820](https://github.com/vrai-lang/vrai/actions/runs/50646936799/job/156279557820) | 513.311s | 35.59s + 365s | 56.2% |

Applying these shares to 716.583s suggests **380–402s gross** on #612.
At an assumed 20s to locate, transfer and validate the objects, that saves
**6m00s–6m22s**. The estimated warm B3 installation takes **5m34s–5m56s**.
The end-to-end workflow drops from 19m07s to **12m45s–13m07s**.
Shard 3 downloaded the full installation in 5s. Cross-run lookup,
verification and restore have not been timed. The different images and
unallocated installation overhead make this a planning estimate. Every
extra second of restore reduces savings by one second. A miss costs the
lookup. A dedicated cold producer also costs runner time, so publish only
on input changes and measure hits and total runner minutes before rollout.

## Trust boundary for a possible later experiment

1. No current producer qualifies. Both successes were PR runs. The existing
   workflow also allows manual dispatch. Reject both, including same-repo
   PRs. [Actions cache visibility](https://docs.github.com/en/actions/reference/workflows-and-actions/dependency-caching)
   allows multiple workflows to share branch caches. A key alone gives no
   producer identity. Use no shared cache entries or prefix matches.
2. Allow only a reviewed, isolated GitHub-hosted producer on a protected
   main push in `vrai-lang/vrai` to publish a fresh object bundle. Trust
   extends to maintainers who can change that code, the pinned tools and
   GitHub's runner and provenance services. Never run candidate code with
   publishing credentials. Use a protected verifier, independent of the
   candidate, with read-only access. Check the successful run and job,
   workflow path and approved workflow revision, repository, event, ref,
   main commit, attempt, artifact ID and digest through GitHub. Verify
   [attested provenance](https://docs.github.com/en/actions/concepts/security/artifact-attestations)
   binding the bundle and its input manifest to that producer.
3. Independently derive a versioned key before compilation on each side.
   Re-run the source firewall and reviewed closure checks. Hash the staged
   bytes, module names and import edges, build logic, flags, clean
   environment, paths, exact image and architecture, full Lean sysroot
   including libraries, and Python runtime. Use an isolated source tree
   with no access to omitted files. Require byte-identical inputs. Never
   accept candidate-supplied keys or receipts as authorization.
4. Verify the bundle digest before extraction. Require exactly one regular
   file per expected module with its authenticated digest, no links, extra
   entries, duplicates or escaping paths. On any uncertainty discard the
   bundle and rebuild cold. Recreate the checker manifest and seal locally,
   rebuild both Rust outputs with the locked toolchain and dependencies,
   and generate a fresh build record, plan, archive and attempt receipt.
   Repeat shard custody checks and all 294 current and 264 pinned cases.
5. Compare against cold results on the same revision, including object
   hashes, seals, verdicts and measured costs. Keep warm measurements
   separate. Replacing a required cold measurement would need an explicit
   policy decision. This prototype changes no workflow or repository setting.
