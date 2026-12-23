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
| verified-full | 0 | State safety with no omitted settings |
| verified-projected | 0 | State safety under explicit `--experimental-allow-projection` consent |
| refuted | 1 | Checked violation with scope, diagnosis and trace length |
| unverified | 15 | No conclusion, with reason and scope when available |

Clap syntax errors retain exit 2. Omissions give setting names and zero-based
positions after linking and inheritance. Pending refinements additionally
give the target and mapping paths. No excluded request is discharged, and
`expect` never supplies evidence. Nonempty constraints remain unsupported.
The merged canonical evaluator supports bounded keys, including the
projected `increment_racy` model.

The trusted checkout supplies Python 3, elan's selected Lean toolchain,
templates and Rust parsing. The theorem starts at the decoded source graph.
The first invocation builds 70 shared modules, up to four at a time, under
`~/.cache/spock-source/<checkout hash>`. Later runs compare the compiler,
source and entire library inventory against the local unsigned manifest.
Remove the affected checkout cache to rebuild after drift. This detects
stale files assuming a trusted local account and manifest.

Each job creates a fresh private directory. `Propose.lean` reads the graph
and model and selects one engine. The order is tuple, map, dispatch,
scatter, timer, then finite replay. For a symbolic engine it first checks for
a short counterexample within 16 states. A candidate failure selects finite
replay instead. Finite replay proposes a closure or a trace. Its budget
defaults to 512 states. `--experimental-source-limit` can reduce both
limits. No probe result serves as a premise of induction. Once an engine
is selected, a failed proof or audit ends the job. No other engine is tried.

* [Subject](Subject.lean) quotes the graph, model and proposals as literals.
* [Verify](Verify.lean) proves `SourceDraft.Claim` with the canonical reader,
  ordered scope and pending obligations. Source equations are left to the
  kernel, which evaluates them while checking the theorem. Only the tuple
  engine also needs arithmetic tactics.
  Neither file imports a search module.
* [Slice](Slice.lean) is used for closures of more than 24 states. Each slice
  proves all successors and diagnostics of at most 24 consecutive states.
  Up to four run at a time. `Verify` joins them with the kernel-checked
  lemmas in [Chunks](../finite/Chunks.lean) and proves that they cover the
  entire closure and every start.
* [Audit](Audit.lean) re-reads the inputs, checks the imported theorem against
  them, reconstructs the evidence and checks engine dependencies. It excludes
  legacy imports, search dependencies and nonstandard axioms. A symbolic
  proof must also not depend on finite closure or replay. Only a successful
  audit with matching inputs and packet can release a conclusion.

[PilotAudit](PilotAudit.lean) makes the checks of the shared `auditBound`
gate with one walk of the proof closure instead of two. The controls run
both gates on five roots and require equal counts.

Each Lean process has a 45 second timeout, so a sliced job can take longer
in total. `SPOCK_SOURCE_TIMEOUT_MS` can reduce the timeout for individual
jobs. Shared compilation, proposal, slices and audit have 4096 MiB per
process. `Verify` has 8192 MiB.

The scatter and timer rules cover `simple::five` and
`real_time_hour_clock::mc` without enumerating states. They are
[specialized schemas](../census/induction/README.md#wave-6-symbolic-rules),
not a general treatment of maps or clocks.

## Reproduce the corpus check

Run `just corpus BINARY OUT` here with an absolute path to a feature-enabled
binary and a fresh output directory. The recipe needs Python 3.10 or newer,
elan and the checkout toolchain. It builds its own caches. The optional
third and fourth arguments set cold and remaining-corpus worker counts.
Each worker can start four Lean processes. Use 1 for both on a small machine.

* The [census](../census/unified/unified.tsv) supplies 294 unique file and
  model pairs. The [review ledger](../review/outcomes.tsv) supplies expected
  results for 47. Only the harness reads these tables. Every invocation
  explicitly consents to state safety projections.
* The default cold run uses four workers, a separate empty home per model
  and a complete library rebuild. Cold refers to the CLI cache. OS file
  caches can remain warm. The warm run prebuilds the library once, then
  measures the same 47 serially. The remaining 247 use a separate warmed
  library with four workers. Timing starts before launching the CLI and ends
  after process exit. The report uses nearest-rank p50 and p95.
* The harness checks unsigned JSON and exit status, rejects diagnostics on
  stderr, compares dispositions, ordered omissions, pending targets and
  mappings, and checks trace lengths and diagnoses for refutations. It
  requires exact cold/warm result equality and checks the profile input
  hashes. All 294 dispositions must agree with the kernel outcomes in
  [coverage.tsv](../census/unified/coverage.tsv). The three JSONL files preserve raw results. [corpus.tsv](corpus.tsv)
  gives one row per identity. A dash for omissions or pending requests means
  no scope was available. An empty list means the scope was read.

Run `just exercise BINARY DUMP` with absolute paths to that binary and
`surface_ast_dump` for the controls. Only the inter-process audit tests
use the dump helper. The CLI parses files directly.

## Controls

A renamed file retains its refutation. An unfamiliar credit model verifies
at full scope. Removing the expectation from `stock_ledger::lost_unit`
still yields a three-state counterexample with slot 0 false and the
`inductive` annotation at position 6 omitted. Changing the one-process
write in `lost_update` from +1 to +2 also refutes slot 0 in three states.

Missing projection consent, nonempty constraints, unsupported
`increment_locked`, a one-state limit, a 1 ms timeout and a changed cached
module return unverified. The audit rejects a changed witness, a changed
engine name and a transplant of the two-process theorem, candidate and packet
into the one-process job. No control issues a receipt.

Eight models use one bare name for two declarations. The default engine finds
a violation in seven. The reader before v1.0.1 could prove six of those
`Safe`. The CLI now returns unverified for these six, refutes the seventh and
verifies the eighth. See [shared names](../canonical/README.md#shared-names-v101).

Both symbolic targets verify under a state limit of 20, and a copy of
`simple` with N = 8 verifies unchanged. Mutants lose the conclusion:

| Mutant | CLI result | Symbolic rule forced |
| --- | --- | --- |
| `simple`, publication conjunct replaced by true | unverified, state limit | kernel rejects the request equation |
| `simple`, publish writes 0 | refuted, slot 2, 2 states | kernel rejects the step equation |
| `simple`, read from the other neighbour | not run | kernel rejects the step equation |
| `real_time_hour_clock`, hour 12 wraps to 0 | refuted, slot 0, 3 states | kernel rejects the step equation |

The last column bypasses selection. The unchanged sources pass in the same
harness. A sliced `barrier::six` job is rejected if a slice is missing or if
the candidate lacks its last state.

## Measured results

The verdicts below were rechecked for v1.0.1. The timings are from before
that fix and were not measured again.

The debug CLI with Lean 4.37.0 matched all 47 reviewed outcomes on both
cold and warm runs. All 33 pinned inputs matched the checkout. The harness
observed 294 distinct identities across 165 model-bearing files with no
panic, silent suite fallback or receipt. The remaining corpus file,
`examples/effects/ring_spec.spock`, declares no model. Only the 47 reviewed
identities enter the latency percentiles.

| Cohort | Full safe | Projected safe | Full refuted | Projected refuted | Unverified |
| --- | ---: | ---: | ---: | ---: | ---: |
| Review ledger | 10 | 32 | 2 | 3 | 0 |
| Other identities | 1 | 4 | 0 | 0 | 242 |
| Total | 11 | 36 | 2 | 3 | 242 |
| Total at 7be0019b5 | 10 | 34 | 2 | 3 | 245 |

Induction proved 25 safe and finite replay proved 22 safe and 5 violations.
These 52 conclusions are all the outcomes known for the frozen v1.0 profile.
Three are new:

* `simple::five` is verified-full by the scatter rule.
* `real_time_hour_clock::mc` is verified-projected by the timer rule. Its
  temporal property at `properties@6` is omitted and not checked.
* `pcr_product::five` is verified-projected by sliced replay of 305 states.
  It omits `properties@9`, `fairness@10` and `refines@11`. The run took
  45.4 seconds under load. A slower host can still reach the slice timeout.

The two `ddmin` results still exclude `step_properties@7`. The 242
unverified identities comprise 213 source refusals, 28 unsupported
constructs and 1 state limit (`ddmin_protocol`). `two_phase_btm` moved from
a state limit to a source refusal in v1.0.1 because three of its types
declare `Done`.

### Latency

The warm rows are a paired run. For each of the 47 models the CLI at
7be0019b5 and this one ran back to back, one process tree at a time, with
the order alternating. Results were identical in every pair.

| Warm, paired | p50 seconds | p95 seconds | Sum seconds |
| --- | ---: | ---: | ---: |
| 7be0019b5 | 5.029 | 32.469 | 423.7 |
| This version | 2.882 | 12.846 | 215.9 |

The host was shared and overloaded, with a one minute load average from 32
to 98 on 16 cores. The median speedup within a pair was 1.76. One model,
`asynch_interface::three_data`, was slower in its pair (5.029 and 5.901).
The 2.5 second median target was not met in this run. The previous
version's published median of 3.479 came from a different run, so do not
compare it with 2.882.

| Cold | Workers | p50 seconds | p95 seconds |
| --- | ---: | ---: | ---: |
| 7be0019b5, as published | 7 | 74.912 | 100.441 |
| This version | 4 | 39.004 | 45.120 |

The cold runs used different worker counts and host load. They are not a
controlled comparison.

Before the change a typical dispatch job spent about 0.3 seconds in
Propose, 0.8 to 1.1 in Verify and 0.5 in Audit on a quieter host. About
0.25 of each phase is process start and imports. Python
startup and the cache hashes took under 0.1. The Rust parser and process
were not timed separately. The savings come from
these changes:

* The elaborator no longer evaluates closed source equations before the
  kernel does, and the kernel does it in one theorem instead of several.
* Plans are quoted as literals. The kernel checks them against the source
  instead of recomputing them.
* The audit walks the proof closure once. Proposal and audit code is
  compiled into the sealed library.
* Finite replay locates successors by index and runs large closures in
  parallel slices.

Every successful job passes the audit. The five audited control roots used
5,771 to 5,943 constants and 1,159 imported modules each, with zero legacy
constants and imports, no search dependency and only `propext`,
`Classical.choice` and `Quot.sound`.
