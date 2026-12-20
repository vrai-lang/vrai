# Outcome contract for graduated finite certification

Proposed schema for [#582](https://github.com/vrai-lang/vrai/issues/582), for review before the driver is changed. It implements the settled decisions recorded with the owner's scope confirmation on [#522](https://github.com/vrai-lang/vrai/issues/522#issuecomment-7878261938) on 2026-12-20: graduated finite mode disables the induction retry, exit 15 is kept with typed statuses, verification failure stays at exit 150, and load and initialization failures are reported separately with no receipt.

Revisions cited. Main is at `f43eaed74`. The proof-only driver and the production receipt are at `60f366d42` on `codex/m8-driver`, abbreviated **m8** below. The driver, `assess` and the Lean proposer exist only on that branch and on `codex/f0029`. This branch starts from main, so its first slice adds the typed outcome vocabulary to `spock_report` and does not yet change the driver (see "Open questions", item 1).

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
{"status": "inconclusive", "obligation": "finite wall limit",
 "stop": {"kind": "exhausted", "resource": "time", "phase": "search",
          "limit_ms": 0, "observed_ms": 0}}
{"status": "inconclusive", "obligation": "InductionSafety: <goal>",
 "stop": {"kind": "open_goal"}}
```

`obligation` stays as the one-line human diagnostic. It is kept because the attempt history and the report readers on m8 compare it to `diagnostic` ([`driver_report.py`](https://github.com/vrai-lang/vrai/blob/60f366d42/formal/experimental/f0029/driver_report.py#L88-L91)). No decision reads it. `stop` is required and typed.

Exhaustion variants (numbers in the second example are placeholders, not measurements):

| `resource` | Fields | Phase | Producer |
|---|---|---|---|
| `states` | `stage` (`initial` or `successor`), `limit`, `observed` | `search` | `DriverSearch.Stop.cap`, duplicated into the conclusion. The attempt row keeps its `cap` field unchanged, because the retry settings digest binds the first row and `driver.py`, `driver_report.py` and `blind_evidence.py` read `attempts[0]["cap"]` |
| `depth` | `limit`, `observed` (optional) | `translation` | the resolver's visit budget on an input the classifier placed in scope. None today, see below |
| `memory` | `limit_bytes`, `observed_bytes` (optional) | `translation` or `search` | none cooperative today, see open question 3 |
| `time` | `limit_ms`, `observed_ms` (optional) | `translation` or `search` | the finite-only wall deadline in section 4 |

**No verification phase exists.** `phase` has exactly two values, `translation` and `search`. A killed verifier, a verifier timeout, a failed audit or a stale packet has no inconclusive encoding and can only take the 150 path. A decoder rejects `"phase": "verification"` as an unknown variant.

**Fields are validated against the CLI's own limits, never read from text.** `assess` receives the effective limits the CLI put in the settings digest and checks:

- `states`: `limit` equals the effective state cap and `observed` equals `limit`, as the cap check in [`proof.rs`](https://github.com/vrai-lang/vrai/blob/60f366d42/spock/crates/spock/src/certified_strict/proof.rs#L338-L346) does today, and the strategy is finite.
- `time`: `limit_ms` equals the effective wall limit, and `observed_ms`, when present, is at least `limit_ms`.
- `memory`: `limit_bytes` equals the effective memory guard, and `observed_bytes`, when present, is at least the guard.
- `depth`: `limit` equals the frozen source depth bound, and `observed`, when present, exceeds it.

A stop whose numbers disagree with the effective limits is malformed evidence (150), not inconclusive. A stop for a resource the invocation does not limit is malformed too.

**Depth is both a refusal and an exhaustion, at different places.** The confirmed scope requires classification independent of translation (#580). Its classifier refuses an input beyond the frozen depth bound with the source refusal `depth`, before any search. That is `unsupported`. A resolver or checker budget tripping on an input the classifier placed in scope cannot become an exclusion, because failure to produce evidence cannot establish one. It is reported as `depth` exhaustion in phase `translation`, and the #536 ledger counts it as a completeness counterexample. Today the resolver reports such a stop as `Stop.declarations`, a refusal. Changing that producer belongs to the classifier work, not to this issue.

`open_goal` is a proof leaf that ended with unsolved goals. It stays for fixed induction and every-N, which remain experimental. Graduated finite mode does not produce it from a proof leaf: finite search either closes, replays, refuses, fails to load or stops on a resource. An `open_goal` under graduated mode is malformed evidence.

Two finite-search stops are neither. `bounded` raises `.openGoal "unclassified step fault"` when `evA` of `next` faults at a state `diagnose` passed, and `.openGoal` with the message when encoding a state for the artifact fails. Both are internal inconsistencies of the proposer, not facts about the model or a budget. This proposes that both become proposer failures (150) in every mode, since neither can be reported as a typed status without guessing its cause (open question 6).

### 3.3 Claim and mandatory rows

| Conclusion | Resolved claim rows | Mandatory rows |
|---|---|---|
| `load_failure` | `unchecked`, `prerequisite_unavailable` with the load detail | same |
| `inconclusive` with `exhausted` | `unknown`, `budget` with the resource name (existing `UnknownReason::Budget`) | same |
| `inconclusive` with `open_goal` | `unknown`, `open_obligation` (unchanged) | same |

Unresolved request rows stay `unsupported`, `unresolved`, whatever the conclusion.

### 3.4 Summary precedence

When an invocation has more than one reason to stop short, the conclusion reports the first of:

1. a checked counterexample (`violation` or `required_violation`), whatever else is open;
2. the first unresolved request, as `unsupported` (today's rule, extended);
3. a load or initialization failure;
4. a resource stop or open goal.

A load failure and a resource stop cannot both occur in one search, because loading precedes the search. The order still matters when a request is unresolved: today's `assess` already replaces an inconclusive conclusion with the first unresolved request, and the same replacement applies to `load_failure`.

### 3.5 Report schema version

The report schema moves from `vrai.evidence-report/2` to `vrai.evidence-report/3`, because a v2 reader that expects `obligation` on every non-unsupported conclusion would misread `load_failure`. The candidate schema stays `vrai.certification/2`.

The CLI writes only `/3`. Readers accept both: a `/2` report is read with its original meaning (no `stop`, no `load_failure`), so saved production reports and sealed blind captures stay rescorable. A `/2` report is never upgraded to `/3` by inferring a stop or a load failure from its text.

## 4. Finite-only mode

A new requested strategy `finite-only` selects graduated finite mode. It is the only mode the graduated claim covers.

- **No retry.** There is no automatic induction attempt. The report has exactly one attempt, `retry_budget` is `null` and `retry_skipped` is absent. A successor cap ends as `inconclusive` with `states` exhaustion.
- **No open goals.** See 3.2.
- **Its own envelope.** The effective limits are `{"states": S, "memory_mib": 16384, "threads": 1, "wall_ms": W}`. `S` defaults to 1,024 and `--max-distinct` may lower it to 1. `W` is a cooperative wall limit on translation and search in the proposal process, measured on the installed driver independently of the retry window, and fixed in the repository before graduation. This document does not propose a value. Until the measurement lands, `finite-only` refuses with `unsupported` and reason `finite-only wall limit not measured`.
- **Settings.** `wall_ms` enters the settings digest only for `finite-only`. The settings, limits and attempt history of `auto`, `finite`, `inductive`, `parametric` and `replay` are unchanged, so saved production reports still replay (the settings rebuild in [`production.py`](https://github.com/vrai-lang/vrai/blob/60f366d42/formal/experimental/f0029/production.py#L159-L193) and the exact limit dictionaries in `cohort.py` and `driver_report.py`).

The wall limit covers the proposal only. Verification runs under the existing guard stops, and a verifier that hits any of them exits 150.

## 5. Evidence failure (150)

Unchanged in substance, listed here so that nothing above can absorb it:

- verifier timeout, crash, nonzero exit, guard stop or failed axiom audit;
- a verifier statement that disagrees with the candidate, the request inventory or the receipt digest;
- inputs, tools or the export changing between proposal and return;
- malformed proposal output, including an exhaustion whose numbers disagree with the effective limits, an exhaustion in a phase that does not exist, or an `open_goal` in `finite-only`;
- a missing or inconsistent production manifest.

No 150 carries a conclusion, a receipt or an artifact.

## 6. Coordination with the production receipt

The production receipt on m8 ([receipt record](https://github.com/vrai-lang/vrai/blob/60f366d42/docs/research/f0029-production-receipt.md)) binds only exit-0 parametric reports, and an incomplete result has no receipt. This contract keeps that:

- The receipt fields, the `vrai.production-elab-safe/2` artifact and the outer receipt hash are untouched.
- Saved-report replay rebuilds first-attempt settings for `selected="parametric"`, `attempt=1` and `retry_budget=None`. None of those inputs change.
- The report version bump to `/3` applies to the outer report object. The replay reader requires exactly `vrai.evidence-report/2` today ([`driver_report.py`](https://github.com/vrai-lang/vrai/blob/60f366d42/formal/experimental/f0029/driver_report.py#L114)). The reader, the scorer and the cohort tools are updated in the same change as the driver, as the driver contract already requires, and accept both versions (3.5).
- The #520 report inherits these statuses. Its independent verifier is not touched here.

## 7. Installed checks that close #582

Each runs through the installed driver and asserts the exit and the typed status, never text:

| Case | Exit | Status and stop |
|---|---:|---|
| initial frontier above the cap | 15 | `inconclusive`, `states`, `initial` |
| successor above the cap, `finite-only` | 15 | `inconclusive`, `states`, `successor`, one attempt |
| cooperative wall deadline in search | 15 | `inconclusive`, `time`, `search` |
| killed verifier | 150 | none |
| stale evidence (packet or source changed) | 150 | none |
| false assumption | 15 | `load_failure`, `assumption_rejected` |
| faulting assumption | 15 | `load_failure`, `assumption_fault` |
| unused faulting constant | 15 | `load_failure`, `constant_fault` |
| empty initialization | 15 | `load_failure`, `no_initial_state` |
| faulting initialization | 15 | `load_failure`, `init_fault` |
| replayed real fault | 1 | `required_violation`, `stepFault` or `predicateFault` |
| refusal before search | 15 | `unsupported` |

The fuel case stays an inherited obligation: `runCalls` returns `.err` at depth 0, the same value as a source fault, so an exhausted unfolding budget could be diagnosed as a step fault. The fragment excludes recursion, and the classifier proof on #532 must show that no in-scope input builds a `.recursive` term. This issue links that proof and does not claim it. No in-scope false verdict has been observed, and none is claimed here.

Ordinary Rust performance is checked with certification off, against the roadmap baseline.

## 8. First slice (this branch)

`spock_report::evidence::outcome` adds the typed vocabulary: `Status` with its exit and receipt rules, `LoadFailure`, `Phase`, `Stage`, `Exhaustion`, `Stop`, `EffectiveLimits` with exhaustion validation, and `Incomplete` for the three exit-15 outcomes with the precedence of 3.4. It changes no existing type, wire record or exit. After the rebase, `proof_only::Conclusion` splits into its decisive variants and `Incomplete`, both tagged by `status` and joined without a second tag, so the exit-15 shapes are defined once and the decisive bytes stay as they are. The driver change, the proposer's typed stops and the installed checks follow once the questions below are settled.

## 9. Open questions

1. **Base.** The driver code is on `codex/m8-driver`, not main. Should the driver slice rebase onto m8 (and land with it), or wait for the F0029 merge to main?
2. **Strategy name.** A new `finite-only` value keeps existing pinned-finite captures rescorable. Reusing `finite` is simpler but changes its settings digest. This proposes `finite-only`.
3. **Memory and time in the guard.** The guard runner reports a `stop_reason` for CPU, memory pressure and wall stops, and `run_leaf` turns every one into a tool failure (150). The driver contract says a killed process stays 150. Should a guard memory or wall stop during **proposal** become `memory` or `time` exhaustion, with verification stops staying 150? This proposes yes for proposal only, since the proposal makes no claim. Until decided, `memory` exhaustion has no producer.
4. **Blind scoring.** The frozen blind protocol scores sealed keys against `status`. A load failure that a sealed key records as `inconclusive` would now read `load_failure`. Does the scorer map `load_failure` to the sealed `inconclusive`, or is a new freeze needed?
5. **Constrained search.** `initial constraint fault`, `no admitted initial state` and an excluded initial invariant come from the filtered search, which the fragment defers. This leaves them as `open_goal` in experimental mode. Confirm.
6. **Proposer inconsistencies.** Should an unclassified step fault and a state encoding failure in finite search exit 150 (proposed), or stay `inconclusive` with `open_goal` in experimental modes only?
