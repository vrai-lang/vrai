# Strict installation acceptance (#607)

Run [Strict installation acceptance](../../.github/workflows/strict-acceptance.yml)
on GitHub-hosted Linux. It runs automatically on pull requests touching the
listed installation, toolchain or measurement paths. The measured revision
is the workflow checkout SHA, normally the PR test merge. Once the workflow
is on the default branch, Actions also offers **Run workflow** on a chosen
ref with a numeric `shards` input. Use **Re-run all jobs** for a new attempt.
An isolated job rerun cannot reuse an earlier attempt's installation.

No repository secrets or write permissions are needed. Checkout uses read
access to contents without persistent credentials. The standard log scan
adds read access to Actions. The workflow adds an installation check.
Repository rules and merge authorization remain with the maintainers.

## What counts as acceptance

One build job calls the experimental `b3-install` recipe on a clean checkout.
It prefixes the stock build record with the checkout revision, verifies the
seal, and sends the receipt digest separately from the artifacts. The
installation tar includes the original sealed compiler and interpreter
locations and expires after one day. It is only for transfer between jobs.
Each shard verifies the archive before extraction, remeasures all verifier
inputs, and compares the local Lean and Python binaries against the manifest.
It checks tool pins during execution and repeats the full verification at
the end. A runner image mismatch requires a fresh workflow attempt.

Every slot runs strict certification and an independent ordinary Rust check
serially for its assigned identities. The latter uses one worker, no cache,
ignores expectations and caps distinct states at five million. Sources come
from the two frozen Git revisions in [the inventories](README.md#snapshots).
Each graph is checked around each attempt. The per-process wall limits are
2,400 seconds for strict and 600 seconds for ordinary Rust.

If the build fails, aggregation stops before requesting the receipt.
The aggregate requires every planned slot exactly once and a successful
matrix. A missing identity, wrong snapshot, stale attempt, unexpected source,
bad digest or changed assignment invalidates the run. No partial aggregate
is published. When complete, both outputs are rescored, and an unavailable
installation, malformed strict envelope or invalid Rust evidence fails
acceptance after publication. A strict certificate must match the relative
entry, file list and graph digest reconstructed from the frozen Git blobs.
The graph check covers the simple module imports in these inventories and
fails closed on unfamiliar import syntax. A Rust verdict requires one JSON
report for the selected model and the corresponding raw process exit.
Invalid Rust evidence is listed under `rust_invalid_evidence` and contributes
neither agreement nor disagreement.
A model-level refusal is a measured outcome. Review regressions and verdict
disagreements before landing. There is no automatic coverage threshold.

## Read and reproduce the evidence

The job summary gives the revision and two SHA-256 digests. Download
`strict-acceptance-<revision>-<attempt>` within 30 days. Its `evidence/`
contains the receipt, commands, budgets, exits, measurements and sanitized
stdout and stderr with digests. The shard checks that sanitization preserves
the verdict, failing request, request statuses and outcome. Only the sanitized
copy is uploaded. The command placeholders identify the verified installation
and the extracted snapshot source root.

From a clean checkout of the measured revision with both snapshot commits
available in Git, run the following recipes
in this directory. They execute no corpus models.

* `just hosted-test` runs fixture, custody, plan and workflow checks.
* `just hosted-plan 12` shows the assignment digest and predicted load.
* `just hosted-replay EVIDENCE NEW_DIRECTORY RECEIPT_SHA256 INDEX_SHA256`
  verifies the downloaded `evidence/` against the summary and regenerates
  all files in `reports/`. Use a fresh output directory. Compare the
  regenerated files byte for byte with the downloaded reports.

Read `current.json` (294) and `pinned.json` (264) independently. Each
identity has its own source digest, requests, failing request, strict and
Rust outcomes, timing, memory and comparison with that snapshot's frozen
strict rows. A new certificate is a gain. Losing a certificate or changing
its verdict or failing request is a regression. Missing means the path
returned no verdict. A disagreement requires two verdicts and compares
the failing request as well. The report separates certified safety,
certified violation, unsupported inputs, load failures, inconclusive
obligations, resource exhaustion and evidence failures. It preserves the
underlying #586 outcome and diagnostic for each class.

Cold cost measures the single B3 build with toolchains already provisioned.
Warm costs sum elapsed seconds for each path on the installed binaries,
excluding checkout, transfer, verification of the archive and queue time.
Memory is Linux wait4 maximum RSS in bytes per command, with maxima across
identities. It does not measure simultaneous process-tree memory. The
cold cost is recorded once in the receipt referenced by both reports.

Initially allow at least 100 seconds per identity. Twelve jobs cover 46
or 47 identities each. The plan assigns longest estimated work first to
the least loaded slot and refuses estimates over 150 minutes per slot.
The verify timeout is 210 minutes. Build and aggregation have 130 and 20
minutes respectively. Use measured `reports/hosted-times.json` from a
complete run as a reviewed update to `ci/baseline/hosted-times.json` to
rebalance subsequent runs. It records combined warm seconds rounded up
by identity, keyed by inventory digest. Check the plan and adjust the
shard count based on actual elapsed times and setup overhead.
