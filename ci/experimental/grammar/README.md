# Experimental grammar and clean installation pilot

Pushes to `codex/infra` run the clean install on GitHub-hosted Linux,
followed by the standard log scan. The grammar job is disabled pending
approval to publish the development fixtures. The workflow has no
required status, shared build cache or result reuse. Gate and the #410
policy are unchanged.

## What the pilot tests

- `just experimental-clean-install` builds the current checkout's locked
  CLI under Rust 1.97 with an empty Cargo target. It copies the executable
  and the public lost-update example into a new directory. One worker must
  pass `one_proc` in three states and report the named invariant violation
  in 12 states for `two_procs` (exit 12). Making the predicate true must
  remove the counterexample. `just experimental-installed-controls BINARY`
  runs only those controls against an existing CLI.
- `just experimental-grammar-pilot SOURCE INPUTS` requires a pristine
  [#576 admission checkout](https://github.com/vrai-lang/vrai/tree/ff633e585551d44c7a63c89324dbe6c66077123c)
  and all 108 development files named and hashed in its frozen
  [inventory](https://github.com/vrai-lang/vrai/blob/ff633e585551d44c7a63c89324dbe6c66077123c/formal/experimental/f0029/challenge/GrammarResults.tsv).
  The coordinator retains the originals. Hosted execution requires an
  approved copy in `ci/experimental/grammar/probes` on the pilot branch.
  This branch omits those files. Missing or changed inputs fail
  `just experimental-grammar-inventory SOURCE INPUTS` before compilation.
  Never include blind submissions, installation trees or captures.
- The grammar job builds its own exporter at the admission revision. It
  compares each two-worker graph with the one-worker baseline byte for
  byte, including the expected `actor-label` lowering refusal. The
  extra serial pass is a pilot control. The job then builds 136 imports
  plus `DriverProbe` and `AdmissionCases` using the existing Lean pin,
  checks the original 36 control graphs against the parallel export and
  runs #576's admission assertions including two derived graphs.
  `just experimental-grammar-stage SOURCE INPUTS EXPORTER` ends after graph
  comparison and control preparation without compiling Lean.
- `just experimental-grammar-test` checks assignments, overlap, worker
  failures and inventory rejection. `just experimental-pilot-lint` runs
  actionlint and the repository workflow tests.

Only export runs in parallel across all 108 probes. Admission covers a
subset. Neither stage issues proof receipts or validates all 108 installed
certification outcomes. Keep the full installed survey, blind trials,
production and structural proof comparisons, and platform measurements
fresh and under their existing controls. Do not use build-profile or
pilot timings for release performance claims.

## Which work overlaps

Review on 2026-12-20 against base `3fdc28b41`. Require matching revision,
toolchain, feature flags, input set, platform and verification scope before
treating a hosted result as covering a local check.

| Work | Existing evidence | Decision |
| --- | --- | --- |
| CLI build and ordinary model controls | [Spock](../../../.github/workflows/spock.yml) runs crate tests, proof mutants and sampled determinism. [Nightly](../../../.github/workflows/nightly.yml) requests full determinism. | Read the matching job before repeating a routine corpus run. An isolated, freshly installed CLI still needs its own controls. |
| Export and admission | [Pipeline](../../../.github/workflows/pipeline.yml) exports the specs and examples. [spock-bins](../../../.github/actions/spock-bins/action.yml) caches release binaries without the admission exporter. The [admission revision's review run](https://github.com/vrai-lang/vrai/actions/runs/50654794833) ran review and log scanning. | Neither the corpus nor review covers these 108 inputs. The pilot repeats the portable admission controls from the installed survey. Compare results before considering removal of a standalone control pass. |
| Mutation and corpus | At `f43eaed74`, [Pipeline](https://github.com/vrai-lang/vrai/actions/runs/50618088489) passed including mutants. [Nightly](https://github.com/vrai-lang/vrai/actions/runs/50626941384) passed proof-certs and determinism, failed contracts/corpus and failed 8 of 21 rule-mutation shards. | Keep the distinct mutation suites. Check the specific successful shard and its clean control before scheduling identical diagnostic work. A green Pipeline cannot clear failed nightly jobs. |
| Lean builds | [Gate](../../../.github/workflows/gate.yml) requires exact-head fragment evidence and conditionally requires lean-queue for affected merge groups. [lean-full](../../../.github/workflows/lean-full.yml) is manual. | Avoid discretionary repeats of a successful matching build. Preserve the required checks, merge-group requirement, nightly differential checks and all freshness-sensitive executions. |
