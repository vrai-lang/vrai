# Experimental unsigned source checks

Use `just build` here for a checkout-local `spock` with the
`experimental-source-certificate` Cargo feature. The default build omits
the options. From the repository root, select one source and one model
with `spock check spock/specs/lost_update.spock --model one_proc --experimental-source-certificate`.
This path bypasses suite grading and rejects other explicit check options.
It emits a single unsigned experimental JSON result and persists no receipt.
No installation, signed statement or production issuer is involved.

| Result | Exit | Meaning |
| --- | ---: | --- |
| verified-full | 0 | State safety. Nothing is omitted and the model has no state constraints |
| verified-full-constrained | 0 | Nothing is omitted, but safety holds only within the listed `constraints` |
| verified-projected | 0 | State safety without the listed settings, under explicit `--experimental-allow-projection` consent |
| refuted | 1 | Checked violation with scope, diagnosis and trace length |
| unverified | 15 | No conclusion, with reason, and with scope once the model is linked |

Clap syntax errors retain exit 2. `scope` lists `omitted`, `constraints` and
`pending`. Each setting has its name and zero-based position after linking and
inheritance. Pending refinements also give the target and mapping paths. A
projected or refuted result can list constraints too. No omitted request is
discharged, and `expect` never supplies evidence.

`semantics` names the Lean definitions that the theorem is stated in:

| Semantics | Statement | Used for |
| --- | --- | --- |
| `v1.1` | [`SourceStatementV11.Claim`](../statement_v11/README.md) | Every replay, with or without `constraints` |
| `v1.0.1` | `SourceDraft.Claim` | Symbolic rules, which v1.1 does not have yet |

Both name the omitted settings, the constraints and the open refinements, so
the theorem itself says what the JSON says.

## No verdict against the engine

Lean accepts a few programs that the Rust engine refuses, such as a struct
pattern in a `let` (`order_pipeline`) or ghost fields (`escrow_ghost`). A
verdict there would certify a model that `spock check` rejects. So the CLI
first loads the model as the ordinary check does and lets the engine compile
it, with a budget of one state. If the engine cannot check it, the result is
unverified with the reason `engine refused: ...`, and Lean does not start.
Its reading of the model must also agree with Lean's on whether there are
constraints.

Then the engine looks for a counterexample to state safety among at most
131,072 states. It ignores fairness and temporal properties, which no verdict
covers. Its answer has two uses, and neither is evidence:

* A trace goes to Lean as a proposal. Lean reads its states, and the kernel
  replays them. The engine's verdict is not read. A trace that cannot be
  followed is dropped, and Lean searches as if there were none.
* If the engine finds a violation and Lean proves safety, or the other way
  round, the result is unverified with the reason `engine disagrees: ...`.
  This happens for no model in the corpus.

One v1.0.1 outcome is lost to the first rule. `order_pipeline::unchecked_discount`
was refuted before, although the ordinary check always refused that file.

## How a job runs

The trusted checkout supplies Python 3, elan's selected Lean toolchain,
templates and Rust parsing. The theorem starts at the decoded source graph.
The first invocation builds 83 shared modules, up to four at a time, under
`~/.cache/spock-source/<checkout hash>`. Later runs compare the compiler,
source and entire library inventory against the local unsigned manifest.
Remove the affected checkout cache to rebuild after drift. This detects
stale files assuming a trusted local account and manifest.

Each job creates a fresh private directory. [Propose](Propose.lean) runs
[Select](Select.lean), which is untrusted and picks one path:

1. A supplied hint is replayed. Nothing is searched.
2. A trace from the engine is followed, and replayed if it holds up.
3. If the scatter or timer rule applies, a search of 16 states looks for a
   short counterexample. Without one, the symbolic rule is used. Replay of
   `simple::five` in v1.1 costs minutes of kernel time, the rule seconds.
4. Otherwise v1.1 searches breadth first and proposes a closure or a trace.
5. If that search ends without a result, a tuple, map or dispatch rule is
   used if one applies. It can prove a model with too many states to replay.

The budget is 4200 states, like that of the v1.1 ledger.
`--experimental-source-limit` can reduce it. Once a path is picked, a failed
proof or audit ends the job. No other path is tried.

* [Subject](Subject.lean) quotes the graph, model, scope and elaborated
  program with its constraints as literals. The kernel checks that they are
  what v1.1 reads.
* `Verify` holds the final theorem. `check.py` writes it for a replay. A large
  closure is split into at most 64 subtrees, and up to four are proved at a
  time. `Verify` joins them. [Symbolic](Symbolic.lean) is the whole of `Verify`
  for a symbolic rule. None of these files imports a search module or the
  reader of engine traces.
* [Audit](Audit.lean) uses [Release](Release.lean) to re-read the inputs,
  restate the claim from them and check the theorem against it. It rebuilds
  the result packet, and excludes legacy imports, search dependencies and
  nonstandard axioms. A symbolic proof must also not depend on finite closure
  or replay. Only a successful audit with matching inputs and packet can
  release a conclusion.

Library modules have a 45 second timeout and 4096 MiB each. The proposal, the
proof modules and the audit have 120 seconds and 8192 MiB. The limits are per
process, so a divided job can take minutes in total. `SPOCK_SOURCE_TIMEOUT_MS` can
reduce the timeout for individual jobs.

## Hints

`--experimental-source-hint FILE` supplies a proposal from outside. Two
formats work, for models with and without constraints:

* A report of `spock check --json` with a trace. Only its states are read.
* A v1.1 certificate, which is a trace or a closure. The format is the one
  `Certificate.ofJson` reads in [V11Cert](../v11/V11Cert.lean):

```json
{"policy": "canonical-v11/1", "model": "two_procs", "failure": ["false", 0], "states": []}
```

`failure` is null for a closure, whose states may come in any order. A trace
lists its last state first. A certificate has at most 4200 states and is not
subject to the search budget. It is never believed: the kernel recomputes
every successor and predicate. A hint that does not check gives unverified with
`hint rejected: ...`, and no search replaces it. The Rust engine does not
export closures.

## Reproduce the corpus check

Run `just corpus BINARY OUT` here with an absolute path to a feature-enabled
binary and a fresh output directory. The recipe needs Python 3.10 or newer,
elan and the checkout toolchain. It builds its own caches. The optional
third and fourth arguments set cold and remaining-corpus worker counts.
Each worker can start four Lean processes. Use 1 for both on a small machine.

* The [census](../census/unified/unified.tsv) supplies 294 unique file and
  model pairs. Every invocation explicitly consents to projections.
* The default cold run uses four workers, a separate empty home per model
  and a complete library rebuild, for the 47 models of the
  [review ledger](../review/outcomes.tsv). Cold refers to the CLI cache. OS
  file caches can remain warm. The warm run prebuilds the library once, then
  measures the same 47 serially. The remaining 247 use a separate warmed
  library. Timing starts before launching the CLI and ends after process
  exit. The report uses nearest-rank p50 and p95.
* The harness checks unsigned JSON and exit status and rejects diagnostics on
  stderr. Every conclusion must equal the one in the
  [v1.1 ledger](../v11/v11_coverage.tsv): status, omitted settings, constraints, diagnosis and trace length.
  Every v1.0.1 outcome must still hold unless the engine refuses the source.
* The report then asks the ordinary check of the same binary about every
  conclusion and every `engine refused` row, and requires agreement. It also
  checks the 33 pinned v1.0.1 inputs. Only the harness reads the ledgers.

The three JSONL files preserve raw results. [corpus.tsv](corpus.tsv) gives one
row per identity. A dash for a scope column means that no scope was available.
An empty list means that the scope was read.

Run `just exercise BINARY DUMP` with absolute paths to that binary and
`surface_ast_dump` for the controls. Only the controls use the dump helper.
The CLI parses files directly.

## Controls

* **Engine.** All four models of `order_pipeline` and `escrow_ghost` return
  `engine refused`. The same graphs passed to Lean directly do get verdicts,
  so it is the engine's refusal that withholds them.
* **Engine traces.** `die_hardest::five_three_three` is past a budget of 300
  states without the engine's trace and refuted with it. A cut, skipped,
  headless, empty or shapeless trace is ignored, and what the report calls the
  outcome changes nothing. A trace altered after the proposal is rejected by
  the kernel.
* **Constraints.** One small machine is refuted without its constraint and
  verified-full-constrained with it. If the constraint excludes a state that
  breaks the invariant, there is no verdict. The theorem is rejected as a
  claim with an empty or another constraint slot, as `F0.V11.Safe` and as the
  v1.0.1 claim. A packet that drops the constraint or names other semantics
  is refused.
* **Hints.** A correct closure, in any order, a correct trace and an engine
  report are accepted under a search budget of one state. A missing or altered
  state, an unsafe closure, a cut or skipped trace, a wrong diagnosis, another
  model, another policy and malformed files are all rejected.
* **Evidence.** The audit rejects a changed diagnosis or state count, a
  removed trace, a changed rule or semantics, and a transplant of the
  two-process theorem and evidence into the one-process job. A divided
  closure is rejected without its last part or its last state.
* **Sources.** A renamed file keeps its refutation. An unfamiliar model
  verifies. Changing the write in `lost_update` from +1 to +2 refutes slot 0
  in three states. Missing consent, unsupported floats, a one-state limit, a
  1 ms timeout and a changed cached module return unverified.
* **Shared names.** Eight models use one bare name for two declarations. The
  default engine finds a violation in seven. The CLI refutes two of these,
  returns unverified for five and verifies the eighth. See
  [shared names](../canonical/README.md#shared-names-v101).
* **Gates.** On seven roots of both semantics the counts of `Release`
  equal those of the shared audit for that semantics.

No control issues a receipt.

Both symbolic targets verify under a state limit of 20, and a copy of `simple`
with N = 8 verifies unchanged. `stock_ledger::conserved` with 5000 units has
5001 states, and a symbolic rule verifies it. Mutants lose the conclusion:

| Mutant | CLI result | Symbolic rule forced |
| --- | --- | --- |
| `simple`, publication conjunct replaced by true | unverified at a limit of 512 | kernel rejects the request equation |
| `simple`, publish writes 0 | refuted, slot 2, 2 states | kernel rejects the step equation |
| `simple`, read from the other neighbour | not run | kernel rejects the step equation |
| `real_time_hour_clock`, hour 12 wraps to 0 | refuted, slot 0, 3 states | kernel rejects the step equation |

The last column bypasses selection. The unchanged sources pass in the same
harness.

## Measured results

The CLI reaches 144 conclusions on the 294 identities, up from 117. The
[ledger](../v11/v11_coverage.tsv) has 148 outcomes. The other four are those
of `order_pipeline` and `escrow_ghost`, which the engine refuses. All 144
equal the ledger, and the ordinary check by the same binary agrees with each:
120 outright, 19 where it fails a setting that the result lists as omitted,
and 5 where it counts fewer states because it reduces by symmetry.

| Result | Count |
| --- | ---: |
| verified-full | 27 |
| verified-full-constrained | 3 |
| verified-projected | 90 |
| refuted | 24 |
| unverified | 150 |

142 conclusions are v1.1 claims. `simple::five` and `real_time_hour_clock::mc`
use a symbolic rule and v1.0.1. Eleven conclusions are about models with
constraints. In the ledger four counterexamples rest on an engine trace,
because the search alone passes its budget.

Of the 52 v1.0.1 outcomes 51 are kept. The other is
`order_pipeline::unchecked_discount`. No verdict flipped. The unverified
identities comprise 89 unsupported sources, 51 state limits, 7 engine refusals,
2 timeouts and 1 memory limit. The ledger has no outcome for the models that
timed out or ran out of memory.

### Latency

The warm rows are a paired run. For each of the 47 reviewed models the CLI at
9fdcb4cdd and this one ran back to back, one process tree at a time, with the
order alternating.

| Warm, paired | p50 seconds | p95 seconds | Sum seconds |
| --- | ---: | ---: | ---: |
| 9fdcb4cdd | 2.120 | 6.691 | 142.1 |
| This version | 1.947 | 4.861 | 112.8 |

One of the 47 is the model that the engine now refuses, in 14 ms. Without it
the percentiles of this version are the same, and the older p50 is 1.983. The
host was shared, with a one minute load average that fell from 41 to 16. The
median speedup within a pair was 1.03: large closures gained, and many small
models are 0.1 to 0.3 seconds slower. Neither symbolic target is among the 47.
In the corpus run `simple::five` took 3.4 seconds and
`real_time_hour_clock::mc` 3.1.

Models near the state budget take minutes. `paxos::three_acceptors`, with 3,921
states, was the slowest conclusion at 228 seconds, three models at a time.

A cold run, which builds the library first, had a p50 of 45.3 seconds and a
p95 of 56.3, two at a time beside other work. Cold and warm results were
identical for all 47.
