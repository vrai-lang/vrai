# Outcome contract for graduated finite certification

Schema and driver contract for [#582](https://github.com/vrai-lang/vrai/issues/582). Sections 1 to 3 were reviewed first. The decisions that followed are recorded in section 9 and implemented on this branch, which starts from the accepted M8.2 at `60f366d42`. It implements the settled decisions recorded with the owner's scope confirmation on [#522](https://github.com/vrai-lang/vrai/issues/522#issuecomment-7878261938) on 2026-12-20: graduated finite mode disables the induction retry, exit 15 is kept with typed statuses, verification failure stays at exit 150, and load and initialization failures are reported separately with no receipt.

Revisions cited. Main is at `f43eaed74`. The proof-only driver and the production receipt are at `60f366d42` on `codex/m8-driver`, abbreviated **m8** below. The driver, `assess` and the Lean proposer exist only on that branch and on `codex/f0029`. The implementation therefore builds on `codex/m8-driver` and leaves its receipt verification and the #520 work unchanged.

## 1. What is wrong today

On m8, the proposer's [`Stop`](https://github.com/vrai-lang/vrai/blob/60f366d42/formal/experimental/f0029/DriverSearch.lean#L13-L27) has three cases: `refused`, `openGoal` and `cap`. Everything that is not a refusal or a cap becomes `openGoal` text:

- `load: constantFault "N"`, `load: fault 0` and `load: rejected 1` from [`Load`](https://github.com/vrai-lang/vrai/blob/60f366d42/formal/experimental/f0029/ModelLoad.lean#L9-L14);
- `initialization fault` and `no initial state`;
- an unclassified step fault and an encoding failure.

The driver maps every one of them to `{"status":"inconclusive","obligation":"<text>"}` ([`propose`](https://github.com/vrai-lang/vrai/blob/60f366d42/formal/experimental/f0029/driver.py#L331-L355)). The state cap survives as a typed `cap` field only in the attempt history, beside the conclusion and not in it. A cooperative wall stop does not exist in pinned finite mode: [`deadline`](https://github.com/vrai-lang/vrai/blob/60f366d42/spock/crates/spock/src/certified_strict/proof/deadline.rs#L8-L9) applies only to the automatic retry window. A guard stop on any proof leaf raises `ValueError` and exits 150 ([`run_leaf`](https://github.com/vrai-lang/vrai/blob/60f366d42/formal/experimental/f0029/driver.py#L125-L159)).

A reader therefore cannot tell a false assumption from a full state table without parsing text.

## 2. Outcomes and exits

One typed conclusion per invocation. The outer `verdict` strings of #566 are unchanged. The nested `evidence.conclusion.status` carries the typed status.

| Status | Exit | Outer verdict | Receipt | Producer |
|---|---:|---|---|---|
| `safe` | 0 | `certified` | yes | accepted finite closure |
| `violation` | 1 | `certified_violation` | yes | accepted replay of a requested invariant |
| `required_violation` | 1 | `certified_violation` | yes | accepted replay of a mandatory check or fault |
| `unsupported` | 15 | `incomplete` | no | CLI gate or classifier refusal, before any search |
| `load_failure` | 15 | `incomplete` | no | `Load` other than `ready`, an initialization fault or an empty start set |
| `inconclusive` | 15 | `incomplete` | no | a typed resource stop, or an open goal outside graduated mode |
| (none) | 150 | `evidence_failure` | no | any verification or transport failure, section 5 |

Every (exit, status) pair is distinct. The three exit-15 statuses differ in `status` alone, so a consumer that only reads the exit stays correct, and one that reads the status never parses text.

**Receipts.** Only `safe`, `violation` and `required_violation` are decisive. Today's `receipt` check in [`assess`](https://github.com/vrai-lang/vrai/blob/60f366d42/spock/crates/spock_report/src/evidence/proof_only.rs#L174-L203) sends only decisive conclusions to the verifier, and a non-decisive one with `Process::NotRun` gets no receipt. The two new shapes are non-decisive, so neither can reach the verifier or hold a receipt.

**Receipt-bearing bytes do not change.** The `Safe`, `Violation` and `RequiredViolation` variants, the verifier `Statement` and the candidate schema `vrai.certification/2` stay byte-identical. The verifier only ever sees decisive conclusions, so adding non-decisive variants to the enum changes nothing it hashes or compares.

## 3. Wire shapes

### 3.1 `load_failure`

```json
{"status": "load_failure", "failure": {"kind": "constant_fault", "key": "N"}}
{"status": "load_failure", "failure": {"kind": "assumption_fault", "index": 0}}
{"status": "load_failure", "failure": {"kind": "assumption_rejected", "index": 1}}
{"status": "load_failure", "failure": {"kind": "init_fault"}}
{"status": "load_failure", "failure": {"kind": "no_initial_state"}}
```

The first three mirror `Load.constantFault`, `Load.fault` and `Load.rejected`. Indices are zero based over the assumption list, including repeats. `init_fault` is `evA` of `init` returning a fault. `no_initial_state` is an empty start set. The order is the load order of `bounded`: constants, assumptions, then initialization.

These are facts about the model, not about the request or a budget. They get no receipt, as decided. A later proof-backed load report (#533's matching load outcomes) can add one without changing this shape.

### 3.2 `inconclusive`

```json
{"status": "inconclusive", "obligation": "more than 1024 states",
 "stop": {"kind": "exhausted", "resource": "states", "phase": "search",
          "stage": "successor", "limit": 1024, "observed": 1024}}
{"status": "inconclusive", "obligation": "finite wall limit of 1 ms",
 "stop": {"kind": "exhausted", "resource": "time", "phase": "search",
          "limit_ms": 1, "observed_ms": 3}}
{"status": "inconclusive", "obligation": "InductionSafety: <goal>",
 "stop": {"kind": "open_goal"}}
```

`obligation` stays as the one-line human diagnostic. It is kept because the attempt history and the report readers on m8 compare it to `diagnostic` ([`driver_report.py`](https://github.com/vrai-lang/vrai/blob/60f366d42/formal/experimental/f0029/driver_report.py#L88-L91)). No decision reads it. `stop` is required and typed.

Exhaustion variants (the time example uses a test envelope, not a measurement):

| `resource` | Fields | Phase | Producer |
|---|---|---|---|
| `states` | `stage` (`initial` or `successor`), `limit`, `observed` | `search` | `DriverSearch.Stop.cap`, duplicated into the conclusion. The attempt row keeps its `cap` field unchanged, because the retry settings digest binds the first row and `driver.py`, `driver_report.py` and `blind_evidence.py` read `attempts[0]["cap"]` |
| `depth` | `limit`, `observed` (optional) | `translation` | the resolver's visit budget on an input the classifier placed in scope. None today, see below |
| `memory` | `limit_bytes`, `observed_bytes` (optional) | `translation` or `search` | none. A guard or host memory stop kills the process and exits 150 (decision 3), and finite-only puts no memory bound in its effective limits, so any memory stop it reports is malformed |
| `time` | `limit_ms`, `observed_ms` | `search` | the finite-only wall deadline in section 4, checked cooperatively by the search before it expands each remaining state. A search that has run out of states is finished, even past the deadline. The CLI and the report reader both require `search` and an observed time |

**No verification phase exists.** `phase` has exactly two values, `translation` and `search`. A killed verifier, a verifier timeout, a failed audit or a stale packet has no inconclusive encoding and can only take the 150 path. A decoder rejects `"phase": "verification"` as an unknown variant.

**Fields are validated against the CLI's own limits, never read from text.** `assess` receives the effective limits the CLI put in the settings digest and checks:

- `states`: `limit` equals the effective state cap and `observed` equals `limit`, as the cap check in [`proof.rs`](https://github.com/vrai-lang/vrai/blob/60f366d42/spock/crates/spock/src/certified_strict/proof.rs#L338-L346) does today, and the strategy is finite.
- `time`: the phase is `search`, `limit_ms` equals the effective wall limit, and `observed_ms` is at least `limit_ms`.
- `memory`: `limit_bytes` equals the effective memory guard, and `observed_bytes`, when present, is at least the guard.
- `depth`: `limit` equals the frozen source depth bound, and `observed`, when present, exceeds it.

A stop whose numbers disagree with the effective limits is malformed evidence (150), not inconclusive. A stop for a resource the invocation does not limit is malformed too.

**Depth is both a refusal and an exhaustion, at different places.** The confirmed scope requires classification independent of translation (#580). Its classifier refuses an input beyond the frozen depth bound with the source refusal `depth`, before any search. That is `unsupported`. A resolver or checker budget tripping on an input the classifier placed in scope cannot become an exclusion, because failure to produce evidence cannot establish one. It is reported as `depth` exhaustion in phase `translation`, and the #536 ledger counts it as a completeness counterexample. Today the resolver reports such a stop as `Stop.declarations`, a refusal. Changing that producer belongs to the classifier work, not to this issue.

`open_goal` is a proof leaf that ended with unsolved goals. It stays for fixed induction and every-N, which remain experimental. Graduated finite mode does not produce it from a proof leaf: finite search either closes, replays, refuses, fails to load or stops on a resource. An `open_goal` under graduated mode is malformed evidence.

Two finite-search stops are neither. `bounded` used to raise `.openGoal "unclassified step fault"` when `evA` of `next` faults at a state `diagnose` passed, and `.openGoal` with the message when encoding a state for the artifact fails. Both are internal inconsistencies of the proposer, not facts about the model or a budget. They are now `Stop.internal`, and the driver exits nonzero with the diagnostic, so the CLI reports evidence failure (150) with no receipt, in every mode (decision 6).

The filtered search, which the fragment defers, keeps its stops as `open_goal` text in experimental mode: `load or initialization failed`, `initial constraint fault`, `no admitted initial state` and the excluded-state checks (decision 5). Finite-only refuses state constraints before search, so it never runs the filtered search.

### 3.3 Claim and mandatory rows

| Conclusion | Resolved claim rows | Mandatory rows |
|---|---|---|
| `load_failure` | `unchecked`, `prerequisite_unavailable` with the load detail | same |
| `inconclusive` with `exhausted` | `unknown`, `budget` with the resource name (existing `UnknownReason::Budget`) | same |
| `inconclusive` with `open_goal` | `unknown`, `open_obligation` (unchanged) | same |

Unresolved request rows stay `unsupported`, `unresolved`, whatever the conclusion.

Rows are derived from the candidate conclusion, before the first unresolved request prevails in the summary (3.4). A reported `unsupported` therefore carries one of these row sets on its resolved claim and mandatory rows:

| Candidate | Reported `affected` | Resolved claim rows | Mandatory rows |
|---|---|---|---|
| this refusal | empty | `unsupported`, `refused` | `unsupported`, `refused` |
| this refusal | any requested keys | `unsupported`, `refused` if named, otherwise `unchecked`, `prerequisite_unavailable` | `unchecked`, `prerequisite_unavailable` |
| `load_failure` | the first unresolved request | `unchecked`, `prerequisite_unavailable` | same |
| `inconclusive` with a stop | the first unresolved request | `unknown`, `budget`, one resource | same; a `states` budget exactly when the attempt has a cap |

A reported `load_failure` or `inconclusive` has no unresolved request row, since one would have prevailed. Every affected key must name a requested key, as Rust checks. The `/3` reader accepts exactly these row sets and reports a row it cannot read as malformed.

### 3.4 Summary precedence

The stop is validated first (3.2). Malformed evidence exits 150 and no precedence can turn it into a refusal. When a valid invocation has more than one reason to stop short, the conclusion reports the first of:

1. a checked counterexample (`violation` or `required_violation`), whatever else is open;
2. the first unresolved request, as `unsupported` (today's rule, extended);
3. a load or initialization failure;
4. a resource stop or open goal.

A load failure and a resource stop cannot both occur in one search, because loading precedes the search. The order still matters when a request is unresolved: today's `assess` already replaces an inconclusive conclusion with the first unresolved request, and the same replacement applies to `load_failure`.

### 3.5 Report schema version

Finite-only reports use `vrai.evidence-report/3`, because a `/2` reader that expects `obligation` on every non-unsupported conclusion would misread `load_failure`. Every other strategy keeps writing `vrai.evidence-report/2` with its existing shapes, including a load failure as `inconclusive` text, so frozen blind scoring is unchanged (decision 4). The candidate schema stays `vrai.certification/2`.

Decoding is strict by version:

- A `/3` report must come from `finite_only`. Its exit-15 conclusion is `unsupported`, `load_failure` or `inconclusive` with an `exhausted` stop, with exactly the fields of 3.1 and 3.2.
- A `/2` report must come from another strategy and must not carry `stop` or `load_failure`. The CLI's `assess` rejects those shapes for the other strategies, and the report reader rejects them in saved reports.
- A hybrid (a `/2` report relabeled `/3`, or a `/2` report with a typed stop) is rejected.
- A `/3` reader checks values as well as shapes: a stop against the effective limits and the attempt's cap, load-failure indices and keys by type, and every claim and mandatory row against the conclusion (3.3). A refusal with no affected request has every row `unsupported`, and only a refusal can carry the `constraints` row. Decisive conclusions carry exactly their variant's fields.
- No reader infers a typed cause from diagnostic text. A historical load failure stays a historical `inconclusive`.

**Rescoring and replay are different claims.** Rescoring reads a saved report with the reader for its version and needs no installation. Receipt replay reruns the verifier and requires the tool identities the report binds, including the installed driver and checker bytes ([`production.py`](https://github.com/vrai-lang/vrai/blob/60f366d42/formal/experimental/f0029/production.py#L208-L210)). This change alters `driver.py` and `DriverSearch`, so a new installation has new tool identities. A historical production receipt replays under the installation that produced it, and a new installation refuses it as stale. Both are installed controls (section 7).

## 4. Finite-only mode

A new requested strategy `finite-only` selects graduated finite mode. It is the only mode the graduated claim covers.

- **No retry.** There is no automatic induction attempt. The report has exactly one attempt, `retry_budget` is `null` and `retry_skipped` is absent. A successor cap ends as `inconclusive` with `states` exhaustion.
- **No open goals.** See 3.2.
- **Its own envelope.** The effective limits are `{"states": S, "memory_mib": 16384, "threads": 1, "wall_ms": W}`. `S` defaults to 1,024 and `--max-distinct` may lower it to 1. `W` is a cooperative wall limit on the search leaf, counted from the leaf's own start, so it covers translation and search in that process. It comes from `finite-only.json` in the installed driver directory, written by the `experimental-finite-only-envelope` recipe with the value and a `measurement` label naming the record that fixed it. The label is copied into the report as given. Nothing checks it against a measurement, so it is a pointer for reviewers, not evidence. The value enters the settings digest of every finite-only run. The file is not part of the tool identity, so installing it leaves the identities, settings and saved receipts of the other strategies unchanged. No value ships in the repository and none is proposed here. Without the file, `finite-only` fails as an installation or configuration error (150), never as a source `unsupported`, and the check runs before any source refusal.
- **No constraints.** A model with state constraints is refused before search (`finite-only refuses state constraints`).
- **Settings.** The strategy is `finite_only` in the settings, the identity and the report, and `wall_ms` enters the settings digest only for it. The settings, limits and attempt history of `auto`, `finite`, `inductive`, `parametric` and `replay` are unchanged, so saved production reports still replay (the settings rebuild in [`production.py`](https://github.com/vrai-lang/vrai/blob/60f366d42/formal/experimental/f0029/production.py#L159-L193) and the exact limit dictionaries in `cohort.py` and `driver_report.py`).

The wall limit covers the proposal only. Verification runs under the existing guard stops, and a verifier that hits any of them exits 150.

## 5. Evidence failure (150)

Listed here so that nothing above can absorb it:

- verifier timeout, crash, nonzero exit, guard stop or failed axiom audit;
- a proposal process that is killed, stopped by the guard or by host memory pressure, or that reports a proposer inconsistency;
- a missing or invalid finite-only envelope;
- a verifier statement that disagrees with the candidate, the request inventory or the receipt digest;
- inputs, tools or the export changing between proposal and return;
- malformed proposal output, including an exhaustion whose numbers disagree with the effective limits, an exhaustion in a phase that does not exist, or an `open_goal` in `finite-only`;
- a missing or inconsistent production manifest.

No 150 carries a conclusion, a receipt or an artifact.

## 6. Coordination with the production receipt

The production receipt on m8 ([receipt record](https://github.com/vrai-lang/vrai/blob/60f366d42/docs/research/f0029-production-receipt.md)) binds only exit-0 parametric reports, and an incomplete result has no receipt. This contract keeps that:

- The receipt fields, the `vrai.production-elab-safe/2` artifact and the outer receipt hash are untouched.
- Saved-report replay rebuilds first-attempt settings for `selected="parametric"`, `attempt=1` and `retry_budget=None`. None of those inputs change, and production reports stay `/2`.
- Replay still binds installed tool bytes. A saved receipt replays only under matching tool identities (3.5). Saved `/2` reports remain rescorable by the version-specific reader on any checkout.
- The #520 report inherits these statuses. Its independent verifier is not touched here.

## 7. Installed checks

The `experimental-outcome-test` recipe runs these through the installed CLI, exporter, driver and stock Lean verifier. It takes a fresh installation of this branch, the unchanged M8.2 installation of its base for historical reports, and a fresh output directory. Each control asserts the exit and typed fields, never diagnostic text. Controls marked *double* run in a disposable copy of the installation whose `driver.py` is a process double around the real driver. The double leaves a marker for each phase it reaches and for each mutation it applies, and every double control asserts its marker, so a double that fails early cannot pass a case.

| Control | Case | Exit | Observed |
|---|---|---:|---|
| cooperative exhaustion | successor cap, `--max-distinct 1` | 15 | `inconclusive`, `states`, `successor`, limit 1, one attempt, no retry |
| | initial frontier above the cap | 15 | `states`, `initial` |
| | 1 ms test envelope | 15 | `time`, `search`, `limit_ms` 1, `observed_ms` at least 1 |
| | installed search with a deadline that counts its checks | | finished past the deadline: closure; deadline at the last state: `wall` |
| load failures | false assumption | 15 | `load_failure`, `assumption_rejected` |
| | faulting assumption | 15 | `assumption_fault` |
| | unused faulting constant | 15 | `constant_fault` |
| | faulting initialization | 15 | `init_fault` |
| | empty start set | 15 | `unsupported` today, see below |
| real replayed faults | overflow in a step | 1 | `required_violation`, `stepFault`, kernel receipt |
| | faulting invariant | 1 | `required_violation`, `predicateFault` slot 0 |
| | lost update | 1 | `violation` |
| | one process | 0 | `safe`, `finite_closure` |
| refusal and configuration | state constraints | 15 | `unsupported` |
| | no installed envelope | 150 | configuration failure |
| | `finite`, `auto` and a capped `finite` run before and after installing an envelope | 0, 15 | same tool identity, settings and limits |
| killed proposal (double) | driver killed during proposal | 150 | no evidence |
| | guard stop for memory pressure | 150 | no evidence |
| killed verifier (double) | driver killed during verification | 150 | no evidence |
| malformed exhaustion (double) | stop limit or attempt cap altered, `open_goal`, untyped stop, verification phase, a load-failure field on a stop | 150 | no evidence |
| | typed stop under `finite` | 150 | no evidence |
| | stage flipped, cap removed, or a time stop beside a cap | 150 | the CLI's stop and cap comparison decides |
| | the same double passing proposals through | 15, 0 | typed `states` stop, then `safe` |
| historical compatibility | base `/2` safe, cap and load reports | 0, 15 | rescored under `/2`; a historical load failure stays `inconclusive` |
| | `/2` relabeled `/3`, `/2` with a typed stop | | rejected |
| | `/2` with `load_failure` and a consistent attempt row | | rejected by the `/2` conclusion rule |
| report reader | the real `/3` cap report with its stop limit changed, its stage changed, or a time stop beside the states cap | | rejected: the stop disagrees with its limits or cap |
| | base production receipt under the base installation | 0 | rechecked |
| | the same receipt under the new installation | | refused; its tool identities differ |
| | a new production receipt under the new installation | 0 | rechecked |

**Empty start set.** The plain checker reports "no initial state was generated" for an `any` initializer whose body requires a false condition. The F0029 frontend refuses that initializer with `Stop.declarations` before search, a completeness gap rather than an exclusion. No other empty-init form tried translates. The control therefore accepts `unsupported` or `load_failure` with `no_initial_state`, and rejects every other outcome. The typed path is implemented in `DriverSearch`, but no installed input reaches it yet.

The fuel case stays an inherited obligation: `runCalls` returns `.err` at depth 0, the same value as a source fault, so an exhausted unfolding budget could be diagnosed as a step fault. The fragment excludes recursion, and the classifier proof on #532 must show that no in-scope input builds a `.recursive` term. This issue links that proof and does not claim it. No in-scope false verdict has been observed, and none is claimed here.

Not yet run: ordinary Rust performance with certification off against the roadmap baseline, and the measurement that fixes the finite-only wall envelope.

## 8. Implementation

- `spock_report::evidence::outcome`: typed statuses, load failures, exhaustion and its validation, and the precedence of 3.4 with validation first.
- `spock_report::evidence::proof_only`: `Conclusion` gains `LoadFailure` and an optional typed `stop` on `Inconclusive`. `assess_in` takes the mode and the CLI's effective limits, converts finite-only exit-15 conclusions to `Incomplete`, validates them, then applies precedence. `assess` keeps the experimental behavior.
- `proof.rs`: the `finite-only` strategy, the installed envelope, the constraint refusal, `wall_ms` in the limits and settings, a cross-check between the typed stop and the attempt's cap, and no retry.
- `DriverSearch.lean`: typed `load`, `internal` and `wall` stops, and a cooperative clock. The earlier reason texts are unchanged, so other strategies see the same proposals.
- `driver.py`: writes `wall_ms` for finite-only, maps typed stops to the `/3` conclusion, fails on `internal` in every mode, and pins `finite-only.json`.
- `driver_report.py`: strict per-version decoding.
- `outcome_cases.py` and the `experimental-finite-only-envelope` and `experimental-outcome-test` recipes.

## 9. Decisions and open questions

Decided after the first review:

1. The driver slice builds on the accepted M8.2 at `60f366d42`.
2. The mode is `finite-only`. Existing finite and auto behavior, settings digests and archived reports are preserved.
3. An externally killed process exits 150, including during proposal. A cooperative, typed resource stop from a working proposer exits 15. Host memory pressure, process termination and ambiguous guard failures are infrastructure failures (150).
4. Frozen blind scoring is unchanged. Historical `/2` captures keep their original meaning, and `load_failure` is never mapped to `inconclusive`.
5. Filtered-search stops stay `open_goal` in experimental mode. Graduated finite mode refuses constraints before search.
6. Proposer inconsistencies exit 150 in every mode, keep the diagnostic and issue no receipt.

Open:

1. **Empty start set.** Should the frontend gap that refuses `require` in an initializer be fixed under #582, or tracked with the completeness work (#580, #536)?
2. **Envelope measurement.** Which record fixes `wall_ms` (workload, host and margin), and does it belong in this repository or with the #522 performance baseline?
3. **Memory.** No cooperative memory stop exists. Is a typed memory stop needed for graduation, or is 150 for every memory stop the final contract?
