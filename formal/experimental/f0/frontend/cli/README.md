# Experimental unsigned source checks

Use `just build` here for a checkout-local `spock` with the
`experimental-source-certificate` Cargo feature, at
`spock/target/gate/spock`. The build is optimized, because a debug build
spends seconds on a large state set. The default build omits the options and
the engine code behind them. From the repository root, select one source and one model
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
| `v1.1` | [`SourceStatementV11.Claim`](../statement_v11/README.md) | Every replay and every registered symbolic proof, with or without `constraints` |
| `v1.0.1` | `SourceDraft.Claim` | Transitional. An older symbolic rule for a model past the cap that has no v1.1 hint |

Both name the omitted settings, the constraints and the open refinements, so
the theorem itself says what the JSON says.

## No verdict against the engine

Lean accepts a few programs that the Rust engine refuses, such as a struct
pattern in a `let` (`order_pipeline`) or ghost fields (`escrow_ghost`). A
verdict there would certify a model that `spock check` rejects. So the CLI
first loads the model as the ordinary check does and lets the engine compile
it, with a budget of one state. A model with a [symbolic hint](#symbolic-proofs)
is only compiled, because `init` may have too many results to list. If the
engine cannot check the model, the result is
unverified with the reason `engine refused: ...`, and Lean does not start.
Its reading of the model must also agree with Lean's on whether there are
constraints.

Then the engine looks for a counterexample to state safety among at most
131,072 states. It ignores fairness and temporal properties, which no verdict
covers. If it finds none and the model has at most 2,000 states, the same
search hands over every reachable state. For that it leaves out the model's
symmetry and view, which would thin the set. If the budget then runs out, a
second search with both looks for a counterexample only. For a model with
constraints the set has the states that they admit, and says that it is
`constrained`. Lean ignores a set whose flag disagrees with the source.

A model with a symbolic hint is not searched at all. The engine then has no
answer, which contradicts nothing and supports nothing.

The answer has two uses, and neither is evidence:

* A trace or a state set goes to Lean as a proposal. The engine's verdict is
  not read. The kernel recomputes every step of a trace, and every successor
  of every state in a set. If a proposal does not prove, it is dropped, and
  Lean searches as if there were none.
* If the engine finds a violation and Lean proves safety, or the other way
  round, the result is unverified with the reason `engine disagrees: ...`.
  This happens for no model in the corpus.

One v1.0.1 outcome is lost to the first rule. `order_pipeline::unchecked_discount`
was refuted before, although the ordinary check always refused that file.

## How a job runs

The trusted checkout supplies Python 3, elan's selected Lean toolchain,
templates and Rust parsing. The theorem starts at the decoded source graph.
The first invocation builds 106 shared modules, up to four at a time, under
`~/.cache/spock-source/<checkout hash>`. Later runs compare the compiler,
source and entire library inventory against the local unsigned manifest.
Remove the affected checkout cache to rebuild after drift. This detects
stale files assuming a trusted local account and manifest.

Each job creates a fresh private directory. [Propose](Propose.lean) runs
[Select](Select.lean), which is untrusted and picks one path:

1. A supplied hint is replayed. Nothing is searched.
2. If the registry has a symbolic hint for this source and model, a trace in the
   request is tried first, and then the [symbolic proof](#symbolic-proofs).
   Nothing is searched, and no start is listed.
3. A trace from the engine is replayed.
4. A state set from the engine is replayed, with or without constraints. Lean
   does not search.
5. Otherwise v1.1 searches breadth first and proposes a closure or a trace.
6. **Transitional.** If the model has more than 2,000 states and a v1.0.1 rule
   applies, the rule is used and the result says `v1.0.1`. No model of the
   corpus gets here, and the two exercises that did now have a v1.1 proof. A
   lower `--experimental-source-limit` does not lead here.

A replayed closure has at most 2,000 states, with or without constraints, and a
search in Lean stops there too. `--experimental-source-limit` can lower this but
not raise it: a larger number has no effect. The binary, the search and
`Select.certify`, which every closure passes, each apply the cap. It is a choice
about cost, not about soundness. The kernel checks every state, at 0.02 to 0.5
CPU seconds each. A larger model needs a symbolic hint. A trace is no closure,
and the cap does not apply to it.

The evidence, the scope, the outcome and the number of states decide how the
kernel proves an outcome, and the audit requires the theorem that belongs to it:

| Outcome | Theorem | How |
| --- | --- | --- |
| Closure of more than 32 states | `F0.V11.Fast.safe` | [`V11Fast`](../v11_cert/README.md): a hint names the place of each successor in the table |
| The same within constraints | `F0.V11.FastC.safe` | [`V11FastC`](../v11_cert/README.md): slot 0 says that a constraint stops the step |
| Trace of more than one state | `F0.V11.replayed` | [`V11Span`](../v11_cert/README.md): spans of consecutive steps, joined end to end |
| The same within constraints | `F0.V11.replayedC` | The same spans, and the constraints admit every state of the trace |
| Any other closure or trace | `closed_safe`, `closedC` or `broken_sound` | A search tree, or the trace in one piece |
| No states at all | `F0.V11.Sym.safe` | [`SymInduct`](../v11_sym/README.md): an invariant over symbolic states |

All of them end in the same `SourceStatementV11.Claim`. The threshold of 32 is
measured. Below it both ways cost the same. At 129 states slots took 22 CPU
seconds and 0.8 GB against 26 seconds and 5.3 GB.

* [Subject](Subject.lean) quotes the graph, model, scope and elaborated
  program with its constraints as literals. The kernel checks that they are
  what v1.1 reads.
* `Verify` holds the final theorem. `check.py` writes it for a replay, and
  divides large jobs into modules that are proved at the same time. A closure
  by slot becomes up to 1,024 slices and a trace up to 12 spans, with at most
  12 processes at once. A search tree becomes up to 64 subtrees, four at a
  time, because each needs more memory. `Slots` modules write the hints for the
  slices and are not imported. [Symbolic](Symbolic.lean) is the whole of
  `Verify` for a symbolic rule. No proof imports a search, the module that
  writes hints or the reader of engine traces.
* [Audit](Audit.lean) uses [Release](Release.lean) to re-read the inputs,
  restate the claim from them and check the theorem against it. It rebuilds
  the result packet, and excludes legacy imports, search and hint dependencies
  and nonstandard axioms. A symbolic proof must also not depend on finite closure
  or replay. Only a successful audit with matching inputs and packet can
  release a conclusion.

Library modules have 45 seconds of CPU time and 4096 MiB each. The proposal,
the proof modules and the audit have 120 seconds and 8192 MiB. A proposal with a
symbolic hint has 900 seconds, because it computes the certificate in Lean's
interpreter. CPU time keeps a
busy host from changing a result. Twenty times as much elapsed time ends a
process that hangs. The limits are per
process, so a divided job can take much longer in total. `SPOCK_SOURCE_TIMEOUT_MS` can
reduce the timeout for individual jobs.

## Symbolic proofs

[symbolic.tsv](symbolic.tsv) lists the models that get a proof by induction over
symbolic states. A row names a source by the SHA-256 of its text, a model, and a
hint file of [`v11_sym`](../v11_sym/README.md). A dash means that the model's
own invariants are the hint. An edited source matches no row and takes the
ordinary path.

The registry chooses which proof is attempted. It never says what the model
means. The theorem is about the graph that the binary parsed, without the hint,
and the audit works out the claim and the eligibility from the inputs again.

* The binary checks consent, loads and compiles the model, and sends the graph of
  the hint beside that of the source. It runs neither `init` nor a search.
* `Propose` writes `sym.json` and there is no `cert.json`. The packet has the
  strategy `symbolic` and no states. If a job has both files, or a replay has
  none, the audit refuses it.
* [SymSubject](SymSubject.lean) has the program without its starts. The kernel
  checks it against the graph (`AroundC`).
* The audit requires `Sym.safe` and the theorems that it stands on. It refuses
  the certificate writer, and every closure theorem.
* A step constraint makes a model ineligible. There is no rule for one.

The certificate says where to cut the two checks into pieces. A wrong cut can
make a proof fail or run out of time, but it hides nothing: `Verify` states the
whole check, and the kernel computes whatever the pieces leave out.

If the proof fails, the result is unverified with `no symbolic certificate: ...`
or `no symbolic proof: ...`, and no search replaces it. If the request has a
trace, that comes first: a trace that checks gives refuted. The binary sends none
for these models, because it does not search them. A hint of your own
(`--experimental-source-hint`) also comes first. The model is then treated like
any other, with the engine's answer.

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
lists its last state first. A certificate has at most 2,000 states and is not
subject to a lower `--experimental-source-limit`. It is never believed: the kernel recomputes
every successor and predicate. A hint that does not check gives unverified with
`hint rejected: ...`, and no search replaces it.

## Reproduce the corpus check

Run `just corpus BINARY OUT` here with an absolute path to a feature-enabled
binary and a fresh output directory. The recipe needs Python 3.10 or newer,
elan and the checkout toolchain. It builds its own caches. The optional
third and fourth arguments set cold and remaining-corpus worker counts.
Each worker can start twelve Lean processes. Use 1 for both on a small machine.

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
  [v1.1 ledger](../v11/v11_coverage.tsv) or the
  [ledger of large models](../v11_cert/v11_cert_coverage.tsv): status, omitted
  settings, constraints, diagnosis and trace length. A conclusion about a model
  that neither ledger decides is reported as such.
  Every v1.0.1 outcome must still hold unless the engine refuses the source.
* The report then asks the ordinary check of the same binary about every
  conclusion and every `engine refused` row, and requires agreement. It also
  checks the 33 pinned v1.0.1 inputs. Only the harness reads the ledgers.

The three JSONL files preserve raw results. [corpus.tsv](corpus.tsv) gives one
row per identity. A run may leave out models of the remaining corpus if
`OUT/deferred.tsv` names them, with the columns `entry` and `model`. The report
counts them as `not-run`, apart from every result. A dash for a scope column means that no scope was available.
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
* **Engine states.** With a budget below the closure, `two_phase::three_rms`
  verifies from the engine's set in any order. A set with a missing, altered,
  repeated or shapeless state is dropped, and so is an incomplete set that fits
  in one slice. The engine exports all 599 states of
  a model whose symmetry leaves fewer.
* **Constrained engine states.** Under a budget of one state a small constrained
  machine verifies from the engine's set, also reordered or with an
  unreachable state that is closed and clean. A set without one of its states,
  the set of the same machine without its constraint, and a set whose flag is
  wrong or missing are ignored.
* **Cap.** A model with 2,000 states verifies, with and without a constraint. With
  2,001 it gets `limit: state count`, whether the limit is left out or is 2,001, 60,000
  or the largest that the option takes. The same holds for a request sent
  to `check.py` directly, for a hint, and for a certificate handed to
  `Select.certify`.
* **Slots and slices.** The kernel rejects a slot that names another state, one
  past the table, a missing or extra slot and an empty list. `Verify` does not
  compile without one of its slices, with a slice used twice or with another
  separating state.
* **Spans.** The same holds for a missing, repeated or shortened span, a step to
  another place and a trace that skips a step.
* **Constrained slots and spans.** The kernel rejects a step or a start said to be
  excluded that is not, an excluded step sent to a state of the table and a trace
  that a constraint stops. The audit refuses a search tree where slots apply.
* **Symbolic proofs.** From the binary to the release: `stock_ledger` with 70,000
  units, `simple` with N = 8, `acp_sb::three_participants` with and without
  consent, and `bakery::two_procs`. One more byte in a source, or a hint of the
  user's, and there is no symbolic proof. The kernel rejects the certificate of
  another model, one with a foreign step and one without predicates. `Verify` does
  not compile without one of its pieces. The audit refuses the writer, two closure
  theorems, a changed strategy, state count, outcome or semantics, a `cert.json`
  beside the proof, and a job without a hint or with one for another model.
* **Trace and symbolic hint.** An unsafe model with a row of its own is refuted
  from its trace, and unverified without one. A trace that is none does not stop
  the proof of a safe model.
* **Hint module.** The audit refuses a proof that imports `V11Hint`, whether or
  not it uses it. It also refuses a large closure that was proved without
  slots, whatever the plan says.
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
  two-process theorem and evidence into the one-process job. A divided search
  tree is rejected without its last part or its last state.
* **Sources.** A renamed file keeps its refutation. An unfamiliar model
  verifies. Changing the write in `lost_update` from +1 to +2 refutes slot 0
  in three states. Missing consent, unsupported floats, a one-state limit, a
  1 ms timeout and a changed cached module return unverified. A module that
  never ends is stopped by its CPU budget.
* **Shared names.** Eight models use one bare name for two declarations. The
  default engine finds a violation in seven. The CLI refutes two of these,
  returns unverified for five and verifies the eighth. See
  [shared names](../canonical/README.md#shared-names-v101).
* **Gates.** On seven roots of both semantics the counts of `Release`
  equal those of the shared audit for that semantics.

No control issues a receipt.

`simple::five` and `real_time_hour_clock::mc` are replayed in v1.1, although a
v1.0.1 rule applies to both. Below their 723 and 216 states a limit gives
`limit: state count` and never the old statement. The v1.0.1 rules themselves
are still exercised, on copies of `simple` and `stock_ledger` past the cap whose
text no registry row matches. Mutants lose the conclusion:

| Mutant | CLI result | Symbolic rule forced |
| --- | --- | --- |
| `simple`, publication conjunct replaced by true | unverified at a limit of 512 | kernel rejects the request equation |
| `simple`, publish writes 0 | refuted, slot 2, 2 states | kernel rejects the step equation |
| `simple`, read from the other neighbour | not run | kernel rejects the step equation |
| `real_time_hour_clock`, hour 12 wraps to 0 | refuted, slot 0, 3 states | kernel rejects the step equation |

The last column bypasses selection. The unchanged sources pass in the same
harness.

## Measured results

**These results are those of `7820a257d`, before the cap became 2,000 states and before
v1.1 admitted more models.** The default limit was 20,000 then. The corpus was not
run again. 20 of the 148 conclusions are closures of more than 2,000 states,
which this version leaves unverified. The [merged ledger](../ledger/README.md)
keeps them and marks them `kept`. What the CLI concludes about the models
admitted since is not measured.

The CLI reaches 148 conclusions on the 294 identities, up from 144. Six models
were not run to the end, so 288 have a result. The run used the default limits.
"The ledgers" below are those of Wave 8.

| Result | Count |
| --- | ---: |
| verified-full | 27 |
| verified-full-constrained | 3 |
| verified-projected | 94 |
| refuted | 24 |
| unverified | 140 |
| not-run | 6 |

The four new conclusions are closures from the engine's state set:

| Model | States | Minutes | In a ledger |
| --- | ---: | ---: | --- |
| `coffee_can::hundred_beans` | 5,150 | 6 | yes |
| `braf::braf` | 6,376 | 64 | no |
| `bcast_byz::four` | 14,424 | 82 | no |
| `allocator_implementation::three_clients` | 17,701 | 41 | no |

The two ledgers together have 156 outcomes. The CLI reaches 145 of them, and the
three above that neither has. All 145 equal the ledgers. The ordinary check by
the same binary agrees with all 148: 124 outright, 19 where it fails a setting
that the result lists as omitted, and 5 where it counts fewer states because it
reduces by symmetry. The other 11 outcomes of the ledgers are missing for
three reasons:

* Four are those of `order_pipeline` and `escrow_ghost`, which the engine refuses.
* `chameneos::four` and `stale_shrink::patient_waits_twice` have more than
  20,000 states, so the default limit stops them.
* `history_read_index::flat`, `quicksort::three_values`, `stale_shrink::patient`,
  `vote_proof::three_acceptors` and `voting::three_ballots` were not run to the
  end. The sweep was stopped here, because large closures take from minutes to
  more than an hour each. `v11_cert` proves all five, but whether the CLI does is not
  measured.

The sixth model that was not run to the end is `flash_with_mutex::mc`, with 8,096
states. No ledger decides it. These six have the status `not-run` in
[corpus.tsv](corpus.tsv), which is not a result of the CLI.

146 conclusions are v1.1 claims. In that run `simple::five` and
`real_time_hour_clock::mc` used a symbolic rule and v1.0.1. They no longer do,
see [below](#the-two-former-v101-models). [corpus.tsv](corpus.tsv) still has the old rows. Eleven conclusions are about models with
constraints. In the v1.1 ledger four counterexamples rest on an engine trace,
because the search alone passes its budget.

Of the 52 v1.0.1 outcomes 51 are kept. The other is
`order_pipeline::unchecked_discount`. No verdict flipped. The unverified
identities comprise 89 unsupported sources, 41 state limits, 7 engine refusals,
2 timeouts and 1 memory limit. The ledgers have no outcome for the models that
timed out or ran out of memory.

### Latency

**All times here come from a busy host.** Other proof runs shared its 16 cores, and
the one minute load average was mostly above 100 and at times above 300. Compare the two sides of a pair,
not these times with those of another run or an earlier version of this file.

The warm rows are a paired run. For each of the 47 reviewed models the CLI at
5e0f8e4c4 and this one ran back to back, one process tree at a time, with the
order alternating. Both binaries have the optimized profile.

| Warm, paired | p50 seconds | p95 seconds | Sum seconds |
| --- | ---: | ---: | ---: |
| 5e0f8e4c4 | 6.075 | 17.449 | 375.8 |
| This version | 5.589 | 15.554 | 346.6 |

The median speedup within a pair was 1.01, so the reviewed models, which are
small, are about as fast as before. The load rose from 85 to 137 during the run. It was not
repeated on a quiet host. Two larger models were paired the same way, once each,
at a load of 143 to 165:

| Model | Version | Result | Seconds | CPU seconds |
| --- | --- | --- | ---: | ---: |
| `sliding_puzzles::klotski` | 5e0f8e4c4 | refuted | 53.3 | 23.2 |
| | This version | refuted | 21.3 | 35.9 |
| `paxos::three_acceptors` | 5e0f8e4c4 | unverified, timeout | 150.0 | 48.5 |
| | This version | verified-projected | 371.8 | 774.8 |

The trace took 2.5 times less elapsed time, but more CPU time, because it is
divided among processes. The closure has no speedup to report. The older version
limits elapsed time and gave up on the busy host.

#### Constrained closures by slot

Both constrained models of `replicated_log` have 1,363 states. The version before
slots (`e55445287`) and this one replayed the same request in turn, twice each, at a
load of 48 to 135, with a warm library:

| Model | Search tree, seconds | Slots, seconds | CPU, tree | CPU, slots |
| --- | ---: | ---: | ---: | ---: |
| `mc` | 114.3, 95.3 | 48.7, 42.8 | 268.5, 253.7 | 242.1, 253.2 |
| `stuttering` | 166.9, 88.2 | 69.5, 64.9 | 275.4, 256.8 | 264.6, 262.7 |

On average that is 2.3 and 1.9 times less elapsed time, and almost the same CPU
time. Slices need less memory than subtrees, so twelve run at once instead of
four. That is where the time goes, not into less work.

#### Symbolic proofs

One run each from the binary to the release, with a warm library, at a load of 16
to 101. Lean interprets the certificate writer, which takes 25 of the 226 CPU
seconds of `bakery::two_procs` and 106 of the 319 of `ewd998::four`. Compiled, it
needs 2 and 8:

| Model | Result | Seconds | CPU seconds |
| --- | --- | ---: | ---: |
| `stock_ledger::large` | verified-full | 4.2 | 6.0 |
| `acp_sb::ac5` | verified-projected | 7.0 | 10.4 |
| `acp_sb::decision_reached_no_fault` | verified-projected | 7.4 | 11.1 |
| `acp_sb::three_participants` | verified-projected | 12.7 | 13.7 |
| `simple::eight` | verified-full | 15.9 | 19.1 |
| `ewd998::small_live` | verified-projected | 24.7 | 77.8 |
| `chameneos::four` | verified-full | 28.3 | 51.1 |
| `ewd998::small` | verified-projected | 34.7 | 82.2 |
| `simple_regular::eight` | verified-full | 76.5 | 95.1 |
| `ewd998::four` | verified-projected | 129.0 | 319.1 |
| `bakery::two_procs` | verified-full | 134.3 | 225.6 |
| `ewd998::five` | verified-projected | 728.6 | 1242.9 |

#### The two former v1.0.1 models

Both now have a v1.1 claim, and the corpus has no other model that could get a
v1.0.1 one. A rule needs a model past the cap that the v1.0.1 reader accepts. Of
the 83 corpus models past the cap it reads 10, and no rule applies to those.
`ba7cbc8d0` and this version ran in turn, twice each, at a load of 66 to 77, with
a warm library. Each cell has both runs:

| Model | States | `ba7cbc8d0`, seconds | This version, seconds | CPU before | CPU now |
| --- | ---: | ---: | ---: | ---: | ---: |
| `simple::five` | 723 | 4.6, 4.2 | 25.5, 19.7 | 3.1, 3.0 | 66.6, 67.7 |
| `real_time_hour_clock::mc` | 216 | 5.1, 3.9 | 8.1, 8.7 | 3.5, 3.4 | 10.5, 10.5 |

This is the price of replaying every state. Symbolic induction in v1.1 should
win it back.

A cold run, which builds the library first, had a p50 of 308.5 seconds and a
p95 of 427.0, with several models at a time beside other work. Cold and warm results were
identical for all 47.
