# One ledger for the v1.1 frontend

[coverage.tsv](coverage.tsv) has one row for each of the 294 identities. `just write` joins it from
the ledgers of the three proof lanes, the start-free loads and the CLI, and `just check` fails if it
is stale. No proof was run to make it. Each row repeats what a lane established and names the lane.

| Lane | Ledger | Run at | SHA-256 of the evidence manifest |
|---|---|---|---|
| `v11`, search in Lean | [v11](../v11/v11_coverage.tsv) | `98f8848b4` | `dd7e976a94a4eecb2086beed9e46348f32328405f8e2628e716ef9f615ebd1cf` |
| the same, 13 models that it could not read before | | `c4e124911` | `1d00320ffe3e7c5b8b22cf5de7a8493ea727976d3741d6fd32106107d9a3ade6` |
| the same, the 3 models of `fp_drift_vs_rational`, which it reads since floats | | `b3f8f12b0` | none: run on one machine with `just prove-some` |
| `v11_cert`, states and traces of the engine | [v11_cert](../v11_cert/v11_cert_coverage.tsv) | `1ef08dce4` | `04cf3e96025f01b92f1efbad0b539c0d957b1ef8501a8e18ea311b50274d67e4` |
| the same, the 7 models that `just prove` still runs | | `2a30d4940` | `06720dac13764a102df3b17e2a1d9c25fc8900de14153a7ad71618c15da93315` |
| `v11_sym`, symbolic induction | [results](../v11_sym/results.tsv) | `ffeb5b7d1` | see [its README](../v11_sym/README.md) |
| `v11_load`, no verdicts | [v11_load](../v11_load/v11_load_coverage.tsv) | this change | see [its README](../v11_load/README.md) |
| the CLI | [corpus](../cli/corpus.tsv) | `a54bf543e`, all 294 on GitHub's runners | [claims.jsonl](claims.jsonl), see below |

| Count | Value | Wave 9 | Meaning |
|---|---:|---:|---|
| `L10` | **229** | 209 | Not automatic coverage: see [lane proofs with help](#lane-proofs-that-rest-on-a-setting-for-one-model). Outcomes that Lean's kernel accepted: 188 safe and 41 violations. 187 from `v11` alone, 10 from `v11_cert` alone by a method set per model, 15 from `v11_sym` alone, 17 from two or three lanes |
| `F10` | **54** | 50 | Those that leave out no setting. Not automatic coverage either |
| `C10` | **190** | 148 | Automatic conclusions of the CLI, all 294 run. 212 with the [hand-assisted](#hand-assisted-conclusions) ones, of a run before their table was removed |
| `R10` | **23** | 39 | Models that no lane reads |

**The CLI results here are older than the CLI.** They are of a run at `a54bf543e`, when `cli/symbolic.tsv` existed. It
has since been removed, and every model over the cap now gets the same attempt from its source. The 22 assisted rows
describe the old run and stay labelled hand-assisted until all 294 run again. They do not say what the CLI concludes
for those models today.

The other 42 have no verdict: 39 only load, and 3 are `starts-not-evaluated`. Those three exhausted memory in `v11`.
Their source, scope and constraints are checked, and [nothing about their starts](../v11_load/README.md)
is, not even that there is one. All 52 outcomes of v1.0.1 hold, each with a proof of agreement. Where two lanes decided the same model, their outcomes, state counts and
failures are equal, and no conclusion of the CLI contradicts Lean. `merge.py` stops otherwise.

## Conclusions of the CLI and their evidence

A conclusion counts only with its result in [claims.jsonl](claims.jsonl), one line each, with the commit that ran and
what the ordinary check said. `merge.py` stops for a conclusion without one, or one that says something else than
`corpus.tsv`, lacks what [corpus.py](../cli/corpus.py) requires of such a claim, or did not pass the ordinary check.
It cannot replay or audit a result. It trusts the file to be what the run produced, which `just record <dir>`
rewrites from the artifacts of a baseline.

Where `v11` refuses a source, the CLI's conclusion counts only if its statement reads more than that lane does:
`ComposeStatementV11` (both claims), `PlacedBehaviorStatementV11` or `AssumeStatementV11`, with the parts that the
statement is about. Every other statement of the CLI reads a source by the same `prepare` as the lane, `Behavior`,
`Orbit` and `Ranking` too, so a conclusion by one is a disagreement and stops the merge. Run the lane again, or find
out which of the two is wrong. Now 17 rows are such: 9 verified-full, 1 refuted and 7 assumptions-checked. They stay
`refused`, with no scope or settings of a lane, so their claims are held to their own evidence and the ordinary check
alone. A model that only loads takes no conclusion.

## How each conclusion was proved

`method` says how, apart from whether a hint assisted. The headline is the automatic general Full proofs, with every
requested obligation proved and no setting left out: **11**. Constrained and projected general proofs are 0.

| `method` | Meaning |
|---|---|
| `general` | Induction over arbitrary states, checked by the kernel, whose derivation an audit has shown to list no states |
| `mixed` | The same with a finite subproof for a required duty |
| `unclassified` | Induction that no such audit has judged. It keeps its verdict and counts as no general proof |
| `finite` | A replay of states or of a trace, which is about the sizes that the model sets |

No claim of the CLI is judged by such an audit, so no row is `general` or `mixed`. The headline is not counted from this
column: see [general proofs](#general-proofs). Every row once:

| `cli` | `finite`, automatic | `unclassified`, hand-assisted | no method | All |
|---|---:|---:|---:|---:|
| verified-full | 71 | 9 | | 80 |
| verified-full-constrained | 2 | 1 | | 3 |
| verified-projected | 58 | 12 | | 70 |
| refuted | 52 | 0 | | 52 |
| assumptions-checked | | | 7 | 7 |
| no conclusion | | | 82 | 82 |
| All | 183 | 22 | 89 | **294** |

[attempts.tsv](attempts.tsv) has a row for each attempt of the CLI: its engine and route, what it ended with and why,
the statement that the audit passed, what is omitted, constrained or pending, the ordinary check, and the costs. The
baseline at `a54bf543e` kept only the result of each identity, so it has one row each, with no route, no costs of the
separate stages, and nothing about other attempts. From this change on `hosted.py` keeps the line that `check.py` writes
for each attempt. An identity can have two: the proof by induction and the finite route. The last one gave the result. `merge.py`
stops if it says something else than the result, or an earlier one says more.

A proof from a proposal has 600 CPU seconds for its writers and the kernel, so one that needs nearly as much can end
otherwise on a busier runner. The line of such an attempt has `proof_cpu_s`, and the summary of a hosted run names each
model over 450. The search of the proposer has 120 CPU seconds of its own: the line has `discovery_cpu_s`, and the
summary names each model over 90.

Every row of a hosted run has the digest of the proposer's policy, and the summary fails for another one. It lists the
candidates for coverage: the full proofs by induction from a proposal. `candidates.txt` of its artifact has them as
`record:` items, and only such a run shows where a proof comes from.

The lanes are no part of these totals, and none of their counts is automatic coverage.

## General proofs

The headline counts proofs of the [automatic proposer](../v11_sym/auto/README.md), and only from the
[origin records](../v11_sym/origin/README.md) of hosted runs. [general_runs.tsv](general_runs.tsv) names the runs to
look at. To count one, add its id and attempt there and run `just write`, which asks GitHub through `gh`.
[general.tsv](general.tsv) then has a row for each of the 294 identities, counted or why not, and a row for each request
or run beside them.

A record counts only if all of this holds, and anything that cannot be checked counts as nothing:

| What | Held to |
|---|---|
| The run | GitHub's API: `f0-proofs.yml` in this repository, started by hand on `main`, this attempt succeeded, no job but those of `record:`, each on a runner of GitHub |
| The commit | on `main` by GitHub, and on the first-parent history of `origin/main` in this clone. A commit of a branch that was merged later does not do |
| The files that judge | the workflow and its action, `hosted.py`, `origin/` and the audits are at the commit what they are in this tree (`JUDGES` in [general.py](general.py)) |
| The files of the run | the artifact of that run and commit, with the digest that GitHub has for it |
| The record | `records.tsv` says `verified`, `verified.json` is the record, exactly the fields of the format with their types |
| Its values | the commit, run and attempt of the run, `off`, `safe`, `full`, no constraints, `no` pins, audit passed, form general |
| The policy | `policy.DIGEST`, computed again from the files of the commit. All counted records have the same one, compared in full |
| The source | the graph of `census/files.tsv` at the commit and in this tree, the file of the entry in this tree, and every file of the graph the same as at the commit |
| The logs of the job | what Lean said of the claim, the audit and the form agrees with the record. The audit lines are those that this tree asks for |
| The ledger | a model of the census that no lane has a violation of and that the CLI does not refute |

A model that holds in two runs counts once, from the newer. A change to a file that judges takes the earlier records out
of the count at the next refresh, so that a proof does not stay general by an audit that has been repaired since. A
repair elsewhere, for example in the Lean library that the statements rest on, does not: take the runs off
`general_runs.tsv`.

### Refresh and check

| Recipe | Asks GitHub | Does |
|---|---|---|
| `just write` | yes | the refresh: writes `general.tsv`, and adds the counted set to [general_history.tsv](general_history.tsv) if it changed |
| `just verify` | yes | fails if a refresh would write something else |
| `just check` | no | what a pull request runs: `general.tsv` holds together with the census, the list of runs and the history |
| `just due` | no | the counted requests whose evidence is 75 days old |

`just check` cannot see that a row was written by hand, or that a file has changed since the refresh. `just verify`
can.

### Evidence that expires

GitHub keeps an artifact for 90 days. Run a counted request again by day 75 (`just due` lists them, and nothing starts
the run), list the new run in place of the old one and refresh. A row whose artifact is gone says `evidence expired`.
It counts as nothing and is printed apart from the refusals, because no proof failed. The dates, totals, run ids,
commits and digests of every counted set stay in [general_history.tsv](general_history.tsv). The files themselves are
not kept in git.

### Taken on trust

Lean is not run here, so the scope, the constraints, the audit and the form are what the job said. The trace of the
files that were opened is not read again. **`proof_sha256` is the digest that the job computed** over the files of its
proof. The artifact leaves out the `.olean` files, so the ledger does not compute it again: what the ledger checks is
the digest of the uploaded archive, which GitHub has. The graph is not dumped again. Whoever may merge to `main`
decides what the job does, and GitHub is believed about its runs, runners and artifacts. Whoever commits `general.tsv`
is believed by `just check`. The list of runs decides what is looked at: leaving a run out can hide a failure and cannot
add a proof. Nothing here shows that the policy was not tuned on a model, or that a source has no help in it.

### Lane proofs that rest on a setting for one model

A setting chosen for a model by its name is per-model tuning. `lane_help` says which proofs of a row have one:

- `v11_cert` takes the method of every model from [models.tsv](../v11_cert/models.tsv). `default` is a method that one
  rule would pick too, a trace for a violation and the engine's states otherwise. The code of the lane has no such rule.
  It reads the table. `table` is a method that only the table picks: `bcast_byz::no_bcast` is loaded in pieces.
- `v11_sym` takes a hint, a template or settings from [targets.tsv](../v11_sym/targets.tsv) for some models.

| Outcomes of the lanes | `L10` | `F10` |
|---|---:|---:|
| With neither kind of help | 208 | 50 |
| Only `v11_cert`, by the default method | 9 | 2 |
| Only `v11_cert`, by a method that the table alone picks | 1 | 0 |
| Only a hand-hinted `v11_sym` proof | 11 | 2 |
| All | 229 | 54 |

The 208 are 204 that `v11` proves and 4 that only `v11_sym` proves, without a hint. All 9 by the default method are over
the cap of 2,000 states. The table marks them `kept`, which by name leaves their earlier proofs standing although no
such model would be run now.

### The other tables with settings by name

Looked for were corpus paths, `file::model` names and source digests in the code and tables of the front end and of
`spock`, apart from tests.

| Table | Feeds | What it sets by name |
|---|---|---|
| `cli/symbolic.tsv`, removed | the recorded run of the CLI | a hint and options for one source digest. It was the only one that the CLI read |
| `v11_cert/models.tsv` | `L10`, `F10` | the method, which models run, and which earlier proofs over the cap are kept |
| `v11_sym/targets.tsv` | `L10`, `F10` | the hint or template, options, pieces, and which models are tried |
| [bounds.tsv](bounds.tsv) | the column `over_cap` | a recorded state count, which decides only between `deferred` and nothing |
| `v11_rank/targets.tsv` | neither, `merge.py` does not read it | hints for rankings |
| `v11_progress/targets.tsv`, `requests.tsv` | neither, `merge.py` does not read them | hints and options for proofs of progress, and which models are asked for them |

No headline CLI result depends on `models.tsv`, in the recorded run or now. The CLI compiles modules of `v11_cert` and
reads no table of it. Of the tables above it read only `symbolic.tsv`, with the `v11_sym` hint that a row named. Now
`spock` and `check.py` read none of them. The search did not look for a model recognized by the names of its variables or
the shape of its source.

## Hand-assisted conclusions

In the recorded run, `cli/symbolic.tsv` gave the CLI a hint or options written by hand for one model, found by the hash
of its source. A conclusion of such a model is not one that the CLI reached from the source alone. Its row says `symbolic.tsv` in
`assisted`, its claim says `assisted`, and it is in no automatic total. The mark is of the run: `just record` reads the
table at the commit that ran, so removing the table did not unmark these rows. A run since then has no table, and marks
none.

| Conclusions of the CLI | Automatic | Hand-assisted | Both |
|---|---:|---:|---:|
| verified-full | 71 | 9 | 80 |
| verified-full-constrained | 2 | 1 | 3 |
| verified-projected | 58 | 12 | 70 |
| refuted | 52 | 0 | 52 |
| assumptions-checked | 7 | 0 | 7 |
| All | **190** | **22** | **212** |

All 22 are symbolic proofs of models over the cap of 2,000 states, so no automatic conclusion is. This is about the
CLI's table only. The lanes have [their own](#lane-proofs-that-rest-on-a-setting-for-one-model).

A row is about states and lists `step_properties` as left out. Of the lanes only `v11_sym` proves them, for the three models of
`coffee_can`. The CLI covers them for more. Where it does, its claim says more than the row, and `cli_steps` says what. The counts
of this table and the next are of all rows, the hand-assisted ones with them:

| `cli_steps` | Rows | Meaning |
|---|---:|---|
| `holds` | 21, 18 automatic | Every step satisfies the properties |
| `empty` | 6 | The setting lists none |
| `false:n`, `fault:n` | 7, 0 | The property at place `n` fails on a step. The row stays `safe`, because every state is, and `cli` says `refuted` |
| `unsettled` | 6 | A state fails first |

The rows list every request of `refines` as left out too, in 32 models. `v11_sym` proves those of `voucher_transaction::issue`
and `barriers::six` since Wave 15, and `merge.py` puts them back so that the row stays about states. `cli_refines` says what the CLI's claim decides:

| `cli_refines` | Rows | Meaning |
|---|---:|---|
| `holds` | 13, 11 automatic | Every request of the model is judged and holds |
| `start:p.i`, `step:p.i` | 0, 1 | Request `i` of the setting at `p` fails at a start or on a step. The row stays `safe` and `cli` says `refuted` |
| `open` | 5, 2 automatic | All are pending |

The CLI has 73 automatic conclusions that leave out no setting, 71 without and 2 with constraints, and 83 with the
hand-assisted ones. 9 of them are of refused sources.
`F10` counts proofs of the lanes, so it did not change. `merge.py` stops if the CLI covers step properties that a row does
not omit, refutes a safe row for any reason but a step, a refinement or a property, judges only some requests of a safe model, or does not confirm step properties that `v11_sym` proves.

`v11_sym` has two more proofs, `stock_ledger::large` and `simple::eight`. Their models are not among
the 294, so they do not count here.

## On GitHub's runners

`just hosted <branch>` runs the CLI on all 294 identities of that pushed branch's head
([f0-baseline.yml](../../../../../.github/workflows/f0-baseline.yml), in 20 shards), with every Lean process held to
8,000 MB as in `v11_sym` (one at a time at that cap, which is what 16 GB holds), and compares `cli`, `cli_steps` and `cli_refines` with `coverage.tsv`. The run fails for a model without a
result, one that differs, one whose claim contradicts the ledger or the ordinary check, and a process that
reaches 8,000 MB. The default limits of a run (10 minutes, 8 GB) are for a user's machine, so this run asks for 7,000 seconds and 16 GB
(`HOSTED` in [corpus.py](../cli/corpus.py)). `just hosted <branch> file::model` is a trial on some models. The other lanes' searches are not
run there, and neither are the cold runs of `cli/corpus.py`.

### Full and quick runs

[The corpus workflow](../../../../../.github/workflows/f0-corpus.yml) calls the full baseline on main daily at
09:37 UTC and on pushes to main touching its listed CLI, limit, writer or proof search paths. Manual runs use
`f0-proofs.yml` with `run=baseline` or `run=baseline quick`.

`just hosted <branch> quick` skips the 30 slowest requests and lists all of them in the partial summary. It applies
the same comparison to every selected request. Missing or changed results fail. The `f0-quick-*` artifacts use
separate filenames and mark the rows partial. The summary publishes no status totals, results table or candidates.
Neither recording nor a full summary accepts those rows. Timings only assign work to runners. They never enter a
proof, change its budget or contribute to automatic coverage.

After a complete full run, fetch its commit locally and run `just hosted-times <run-id>` here with the latest such
run. Review and commit [hosted-times.json](hosted-times.json). The recipe downloads the shard artifacts and reads
`ms` from each result row. The attempt logs may contain several stages or none. A failed comparison can still
supply times if every request returned a result. The refresh rejects older run IDs, mixed commits, policies that
differ from the measured commit, errors, duplicate rows and partial data.

Planning checks the [census manifest](../../census/files.tsv) digest (sources and imports), exact request set and
positive integer milliseconds. A stale or malformed file stops planning. After a corpus change, omit the file
for one full run to bootstrap from the old warm estimates. Quick requires measurements. The measured policy
can precede a search change, so the times are estimates. Both plans take the longest remaining request first,
breaking ties by entry and model, and assign it to the least loaded shard.

[Run 51888886724](https://github.com/vrai-lang/vrai/actions/runs/51888886724) had 294 timed rows and 293 attempt
logs. The rows took 17.36 hours. On 20 runners the predicted longest shard falls from 164.1 to 116.7 minutes
(two requests each reach the 7,000-second limit). Quick keeps 264 requests, 4.57 hours of work and a longest
shard of 13.7 minutes. These exclude the build, setup, ordinary checks and queues. The measured jobs used
about 1,071 runner-minutes including overhead, roughly 18 runner-hours per day plus another 18 per matching push.

## The cap of 2,000 states

The table was recorded when no closure of more than 2,000 states was replayed. The CLI now defaults to 10,000
and accepts larger requests ([how a job runs](../cli/README.md#how-a-job-runs)). The other lanes still stop at 2,000. The column
`over_cap` says what 2,000 means for a row:

- `kept`, 38 rows: a closure over the cap that was finished before there was one. It counts, and is
  not run again. In the recorded run the CLI concluded the 7 that have a symbolic proof too, hand-assisted.
- `symbolic`, 15 rows: only a proof that lists no states. In the recorded run the CLI concluded all 15, hand-assisted.
- `deferred`, 41 rows: over the cap and unfinished. It needs a proof of that kind.

One row has no outcome although it is not known to be over the cap: `inner_serial::mc`, whose search ran out of
time. The engine counts 195 states.

`states` is `>n` where counting stopped. For six models no lane recorded a count, so
[bounds.tsv](bounds.tsv) has one from `spock check --max-distinct 20000`. It decides only between
`deferred` and nothing. The 219 million states of `ewd998::four` are the figure in the notes of the spec.
