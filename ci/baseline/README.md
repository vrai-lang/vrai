# Full-corpus certification baseline (#586)

For fresh installation acceptance use the [hosted workflow](hosted.md).
The recorded runs below describe the historical baseline.

Phase 1 is the accounting. It enumerates every identity before anything runs, so the
F0029 run of phase 2 cannot drop a selection without failing aggregation.

An identity is an entry file under `spock/examples` or `spock/specs`, paired with one model
the exporter lists for it. [`inventory.py`](inventory.py) reads each snapshot from
`git archive` with replacement refs disabled. For every identity it records:

* the import graph: each file's path, module, SHA-256 and `use` imports;
* the base chain and the effective settings after `..base;` replacement, with the model
  that set each one;
* the ordered request identities, `KEY[i]:ITEM` over `assumptions`, `invariants`,
  `step_properties`, `properties`, `inductive`, `rankings` and `refines`.

## Snapshots

| Snapshot | Revision | Entries | Identities | Requests | Inventory SHA-256 |
| --- | --- | ---: | ---: | ---: | --- |
| [pinned](snapshots/pinned.json) | `8fa28feb6` | 153 | 264 | 751 | `2b19640fc3c090b5` |
| [current](snapshots/current.json) | `f43eaed74` (origin/main) | 166 | 294 | 817 | `04fd61b5dd634768` |

* **Pinned snapshot.** It reproduces exactly the 264 identities of
  [research/translation-gaps](../../research/translation-gaps/inventory.jsonl), and the run
  checks that on every build. Its request counts match that census: 327 invariants, 42 step
  properties, 37 refinements and 151 temporal properties. It also has 162 assumptions,
  24 inductive entries and 8 rankings.
* **Current snapshot.** It is enumerated independently, from its own archive listing.

[`changes.json`](snapshots/changes.json) lists the differences between the snapshots:

* 30 identities added, in 13 new entries;
* 0 identities removed;
* 112 identities whose import graph bytes changed. Some of those changed only in an
  imported file (15, such as ewd840 through sync_termination_detection), and 21 changed their
  effective settings. None changed its requests;
* 152 identities unchanged.

An identity with changed bytes is a different identity for accounting. Answers never move
between snapshots by name.

Both inventories were enumerated with the exporter whose SHA-256 is `bcfd7cf35db08bb9`,
recorded in each inventory. `just verify DUMP OUT` rebuilds both at their recorded revisions
and requires identical bytes.

## Rows

[`rows.py`](rows.py) defines one row per identity and path. The paths are:

* `rust`: the ordinary `spock check --json --ignore-expect`;
* `certified_run`: `--experimental-certified-run`, a certificate bound to an engine run;
* `certify`: proof-only `--experimental-certify` (auto).

A row names:

* its snapshot, revision and inventory digest;
* the identity, its source digest and the path;
* an outcome;
* a verdict, plus the failing check for a violation: a request identity, or
  `mandatory:` with typing, deadlock, fault or initialization;
* a status for every request: `established`, `refuted`, `open`, `refused`,
  `not_checked` or `unrun`. Only `established` is success;
* wall time and peak memory for the process and for each verifier phase.

The outcomes are:

| Outcome | Meaning |
| --- | --- |
| `ordinary_rust` | the Rust checker answered (`rust` only) |
| `engine_certificate` | a certificate bound to an actual engine run |
| `proof_only` | a checked proof with no engine run (`certify` only) |
| `unsupported` | a construct outside the fragment |
| `load_failure` | the source did not load |
| `resource_exhausted` | a state, memory or time budget ran out |
| `open_obligation` | an obligation was neither closed nor refuted |
| `verifier_failure` | an evidence failure (driver exit 150) other than a load failure or guard stop |
| `unavailable` | the needed path cannot run here |
| `unrun` | not yet attempted |

Only the three answers carry a verdict (`safe` or `violation`), and no other outcome may
mark a request established.

Aggregation fails in any of these cases:

* a row is missing for an identity and path, duplicated, or outside the inventory;
* a row's snapshot, revision or inventory digest differs from the inventory's;
* a row's source digest differs, so a receipt from changed sources cannot be reused;
* a row's request accounting differs from the inventory;
* a failing check is neither a request of the identity nor mandatory.

## Baseline run

[`run.py`](run.py) runs each identity down each path, one process at a time. Every Lean
leaf runs under the installation's guard. It appends one attempt to `attempts.jsonl`, with
exit, wall time, peak RSS and the digest of the stdout it retains. It also re-hashes every
graph file against the inventory before each identity. `score` derives rows from the
retained output only.

Each [`results/SNAPSHOT`](results) directory holds the run's `manifest.json` (tools, pins,
budgets and host), `attempts.jsonl`, `output.tgz`, `rows.jsonl` and `aggregate.json`.
`just rescore SNAPSHOT OUT` rebuilds both result files from the retained output and
requires identical bytes.

**Publication copies.** The [pinned](results/publication/pinned.json) and
[current](results/publication/current.json) provenance files link the copies here to
the captures at `9cd3e578f`. Each records the inventory, original and published
SHA-256 digests for changed artifacts and streams, and the shared digests of
unchanged files. The original captures and their digests remain at the source commit.

Historical commands and diagnostics use `$INSTALL` for the installation, `$OUT` for
that snapshot's run directory, `$HOME` for the home directory and `$TOOLS` for the
runner directory. These are literal labels. Each attempt's `stdout_sha256` covers
the bytes in its published archive. All four archives omit host ownership, extended
attributes and filesystem sidecars. Strict stream contents are unchanged.

For each snapshot, `just rescore`, `just strict-rescore` and `just slice-report`
reproduced the same rows, timings, aggregates and classification reports from the
original and published copies. The historical and strict runs share their snapshot's
inventory. Keep each snapshot's results separate.

The [archived proof-only reader](proof_only_v2/driver_report.py) matches the reader
digest in both manifests. It reads the version 2 reports produced for this baseline.
Its three helpers come from the same driver at `9cd3e578f`. Keeping these here lets
the baseline replay independently of the installed driver's report version.

**Setup.**

* Host: macOS on arm64, 2026-12-20.
* Driver installation: pins `c83d172dc6e70c8c`, mise Python 3.14.7 and the host guard
  `<tooling>/lane_lean.py`. Its Lean leaves are byte-identical to `f19054b8c`.
* Spock CLI: `bb2128eef4f7596f`, reporting `spock 0.18.0 (bf4993d60)`. That commit is on
  `codex/m8-driver`, which forked from main at `cd6d7eb87`, 52 commits before the current
  revision. Main still refuses the six current Rust load failures (ghost fields, generic
  functions, struct patterns in `let`), so they are not tool lag.
* Exporter: `bcfd7cf35db08bb9`.
* Budgets:
  * Rust: 600 s and 5,000,000 states, one worker.
  * Certify: auto, with the driver's 1,024 states, one Lean thread and the 16 GiB guard,
    plus a 3,600 s backstop.
* Harness: the run started from `a20eb4b19`. The scoring code it uses is in this commit,
  and rescoring reproduces both result sets.

| Path | Outcome | Pinned (264) | Current (294) |
| --- | --- | ---: | ---: |
| rust | ordinary_rust: safe | 123 | 199 |
| rust | ordinary_rust: violation | 51 | 72 |
| rust | resource_exhausted | 8 | 16 |
| rust | open_obligation | 0 | 1 |
| rust | load_failure | 82 | 6 |
| certified_run | unavailable | 264 | 294 |
| certify | proof_only: safe | 16 | 16 |
| certify | proof_only: violation | 8 | 8 |
| certify | resource_exhausted | 23 | 23 |
| certify | unsupported | 111 | 203 |
| certify | verifier_failure | 24 | 37 |
| certify | load_failure | 82 | 7 |

Request statuses, with 751 pinned and 817 current requests in all. A safe Rust answer leaves
`inductive` and `rankings` not checked, because the engine ignores them (only `spock prove`
uses them):

| Snapshot | Path | Established | Refuted | Open | Refused | Not checked |
| --- | --- | ---: | ---: | ---: | ---: | ---: |
| Pinned | rust | 350 | 51 | 336 | 0 | 14 |
| Pinned | certify | 31 | 8 | 79 | 224 | 409 |
| Current | rust | 601 | 72 | 129 | 0 | 15 |
| Current | certify | 31 | 8 | 79 | 487 | 212 |

Cost by stage (pinned / current):

| Stage | Wall time | Peak RSS |
| --- | --- | --- |
| Rust processes | 3,137 s / 4,472 s | 2.6 / 3.3 GB |
| Certify processes | 812 s / 731 s | 11.0 GB, both on FiniteVerify |

**Agreement.** The 152 identities whose sources did not change have identical rows on
both paths in both snapshots. 24 identities in each snapshot have both a Rust answer and a proof-only
answer. The verdicts and failing checks agree on every one. The 42 G2 cohort identities
give 13 safe, 7 violations and 22 caps on both snapshots, matching the
[published G2 result](https://github.com/vrai-lang/vrai/blob/f19054b8c/docs/research/f0029-g2.md#installed-automatic-retry-results).

**Findings.**

* **The pinned corpus no longer loads.** The current CLI rejects 82 of the 264 pinned
  identities: 78 use the retired `|...|` closure syntax and four put `any T` inside a
  `Map`. These are load failures on both paths. The pinned baseline therefore measures
  today's tools against old sources.
* **Certify fails on every `refines`.** Every model with a `refines` request (24 pinned, 37
  current) makes `--experimental-certify` exit 150 with "cannot key request: invalid
  qualified name", where Rust answers. It is a key failure, not a refusal. See the
  reproducer in [`reproducers/refines-keying`](reproducers/refines-keying).
* **No engine-bound certificates.** The `certified_run` path is unavailable. Its
  `certified-check` and the feature-built `spock` come from
  `formal/experimental/certified`'s `build`, which runs `lake build` and `cargo` outside the
  guards. No identity has an engine-linked certificate here.
* **Most refusals are by request kind.** The largest current refusals are
  "only state invariant requests are supported" (123), "model frame or policy" (51) and
  fairness (14).
* **#584 still splits production.** `just one` on the three
  `ci/differential/regressions/range-endpoint-*` files, using this installation and the
  CL-diff production build: Rust and F0029 both reach `0 -> 1` on all three. Production
  calls `range-endpoint-reuse` safe and agrees on the other two.
* **One Rust run needs proof.** `ddmin.ddmin_unbounded` makes `spock check` prove the
  unbounded model by induction. Five well-definedness obligations fail without a reachable
  witness, so the row is `open_obligation`.

```sh
just test
just inventory DUMP CURRENT_REVISION OUT
just baseline INSTALL OUT        # run, score and aggregate both snapshots
just rescore current OUT         # recheck a published result without running anything
```

## Strict certified-run scoring

`certified_run` rows are read by `strict.py`, not by the proof-only reader (whose contract
requires `engine == "not_run"`). It reads the envelope of
`spock check --experimental-certified-run --experimental-require-certification` as the CLI
prints it (`certified_strict/search.rs`) and accepts exit 0 or 1 only when the report, the
checker's claim and the engine's own report name the same run, model and request inventory.
Exit 15 (an installation with no sealed verifier), a damaged installation and every refusal score
as non-answers; a reading that does not fit is a `verifier_failure`. It is pinned to the CLI that
built the installed checker: the older proof-path envelope (no claim) is rejected on purpose.

```sh
just capture-strict INSTALL SCRATCH OUT   # real outputs of the installed CLI, with a damaged copy
just adopt-strict OUT                     # into fixtures/strict/real
just strict-controls                      # remove each guard; its test must go red
just dispatch-red BASE                    # the harness before this change scores the same runs red
```

### Strict run over both inventories (B3 installation)

`results/strict/{pinned,current}` hold the retained output, rows and report of
`just strict-baseline` with a sealed installation (`$INSTALL` in the manifests):
`spock` sha256 `e5a2f5ab…`, built from `eaf9880e8` (`codex/m8-driver`, `experimental-rust-evidence`),
checker seal `e10aa665…`. Each report's tool identity must equal those pins. `just strict-rescore
SNAPSHOT OUT` reproduces rows and report byte for byte without running a checker. The published
`rust` and `certify` rows are kept unchanged beside the new `certified_run` rows.

| certified_run (B3) | pinned | current |
|---|---|---|
| engine certificate: safe / violation | 1 / 1 | 1 / 1 |
| unsupported (outside the invariant-only slice) | 173 | 275 |
| load failure | 82 | 7 |
| verifier failure (checker declined after the search) | 7 | 10 |

The legacy flavor (in-tree envelope without a claim) has a parser with controls but no installation
on this host, so it is recorded as unavailable and never scored from a B3 run.

Pin binding covers certified answers and legacy incomplete reports only: those print the tools they
ran under, and the scorer requires them to equal the installation's pins. A refusal or an evidence
failure prints no tool identity, so those rows are bound only by the runner, which reads the
installation before the run, right after each identity's run, and at the end. Host paths are
replaced by `$OUT`, `$INSTALL` and `$HOME` (`just strict-publish`) before results are committed.

`readiness_rejected` marks a checker refusal in its first process (`RustSearchReadiness`), before
any proof ran. Each report counts those by reason (scope admission, `unsupported value BitVec`,
`unknown Type Rational`, `plain check`); `scope_admission` is the first reason alone. A proof that
fails later (`tcommit three_rms`, "unsolved goals") stays a plain verifier failure.

### What keeps a model out of the strict slice

The strict CLI refuses 275 of the 294 current identities with one message, "outside the explicit
invariant capture slice". `just slice-facts SNAPSHOT INSTALL OUT` reads the lowered model fields that test
reads, from the CLI's own `--ir-json`, and `just slice-report SNAPSHOT JSON MD` turns them into
capabilities, their overlap and the cheapest additions (`results/slice/current` and `results/slice/pinned`; pinned: 173 refused, 9 past the slice, 82 do not load). The reading is checked
against the strict run: every refused identity must have a blocker and every identity past the slice none
(`slice-controls` removes each check and requires its test to go red). The identities that do not load (7 current, 82 pinned)
have no lowered model and are not classified; the 12 current (9 pinned) past the slice fail later, in the checker.

#### Expansion options

"Admitted" means the model passes the slice test. "Certifiable" means the checker would plausibly
issue a certificate. The only measured conversion is the 12 current identities already past the slice:
2 certified, 10 refused later (5 scope admission, 2 `Rational`, 1 `BitVec`, 1 `plain check`, 1 `three_rms`
unsolved goals). That is about 17%, so certifiable counts below are estimates, not measurements. That 12 all have `deadlock = false`
and none is refused for a missing capability, so they do not represent the deadlock-on models options 1 to 3
would admit. Options 1 to 3 also assume the deadlock-closure project below is done; option 0 does not.
Identities admitted of the 275 current refusals (173 pinned), best sets:

| option | admitted (current / pinned) | est. certifiable | cost | note |
|---|---|---|---|---|
| 0. none: fix the 10 identities already past the slice | 0 new | up to +10 (5 scope admission, 3 type, 1 `plain check`, 1 proof) | M | checker-side: sibling-model scope admission (5), `Rational` and `BitVec` support (3), the `plain check` refusal (1), `three_rms` proof (1). No Rust change. |
| 1. deadlock checking | 16 / 15 | about 3 of 16 | L | see feasibility |
| 2. 1 + assumptions | 38 / 37 | about 6 | L | needs the slice's `m.assumptions.is_empty()` conjunct lifted and a checker obligation for assumptions (not located in the sources at `eaf9880e8`). |
| 3. 2 + models without invariants | 55 / 49 | about 9 | L | no-invariant models only check deadlock, so they need option 1. |

Admitted counts are exhaustive best sets of the capability overlap, so the 4 and 5 capability bests
(68, 96) are not extensions of this list. Admission does not imply a certificate: the checker can still
decline, as the 10 refusals above show.

Two caveats on the counts. The temporal classes (leads-to, eventually, always, and so on) are searched
as independent capabilities, although supporting one probably supports several. The "expect" blocker
means an `expect` setting is present at all, including `expect = ok`, which is what the CLI refuses.

Deadlock is mostly a default, not a missing feature. 111 of the 173 pinned and 173 of the 275 current
refusals have it as a blocker because the lowering default is `deadlock: true`
(`spock_types/src/lower.rs:7721`) and the slice needs `deadlock = false`. A model that adds
`deadlock = false` passes that conjunct today, with no verifier change, and the certificate then says
exactly what was checked: the invariants, with deadlock freedom not claimed. That is the cheap lever.
It changes the model being certified, so it is an authoring decision, not a result for the unchanged
corpus. Certifying models that leave deadlock checking on is the project described next.

Deadlock feasibility (read-only, `eaf9880e8`):

- The slice excludes it with one conjunct, `!m.deadlock` (`search/input.rs:154`). The default is true
  (`lower.rs:7721`), so every model that never wrote `deadlock = false` is refused; 16 current (15 pinned)
  identities have it as their only blocker.
- Widening that test alone is not enough. The engine reports a deadlock as `Outcome::Deadlock` (exit 11,
  `spock_engine/src/report.rs:255`, produced at `search.rs:4332`). `observe.rs:134` bails on anything but
  `(Ok, 0)` and `(InvariantViolated, 12)`, `acceptance.rs:130` bails on any other answer, and
  `checker.rs:141` has only `Answer::Closure` and `Answer::Invariant`. A deadlock trace has no answer kind.
- A deadlock-free closure with `deadlock = true` needs an obligation that every reachable state has a
  successor. I found none in the sources at `eaf9880e8`. The predecessor kernel has one:
  `formal/experimental/invocation/Proof.lean:135` (`!deadlock || !ys.isEmpty`), with a negative control at
  `:419`. Whether the B3 checker (`RustSearchReadiness.lean` and the compiled modules) enforces anything
  like it is unverified.
- The B3 search path carries no deadlock obligation. It builds its own inventory in `search/input.rs`
  with only the initialization and type-check mandatories. The `Mandatory::Deadlock` insert at
  `certified_strict.rs:634` is in `inventory` (:622), the in-tree legacy typed-model path, where an exit 0
  marks mandatories engine-established with no Lean evidence, so it is no evidence that B3 could certify one.
- Verdict: a project, not a one-line widening. Closure with deadlock needs a Lean obligation plus a
  regenerated seal. Deadlock violations need a new `Answer` kind, an exit 11 arm in `observe.rs`, and a
  trace-checking theorem. Most models that default to `deadlock = true` and have terminal states would
  exit 11, so the first half alone certifies only the cyclic ones.

Ranking by expected certificates per unit cost: option 0 first (up to 10 certificates, no new proof
surface, but it is checker work, not a slice change), then the closure half of option 1 (about 3 for
a bounded Lean obligation), then assumptions.
