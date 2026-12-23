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
The first invocation builds 59 shared modules under
`~/.cache/spock-source/<checkout hash>`. Later runs compare the compiler,
source and entire library inventory against the local unsigned manifest.
Remove the affected checkout cache to rebuild after drift. This detects
stale files assuming a trusted local account and manifest.

Each job creates a fresh private directory. `Propose.lean` reads the graph
and model. If tuple extraction succeeds, it first checks for a short
counterexample within 16 states. A candidate failure selects finite replay.
Otherwise the job attempts induction. Without a tuple extraction it proposes
finite closure or a trace. The finite budget defaults to 512 states.
`--experimental-source-limit` can reduce both limits. No probe result
serves as a premise of induction. Failed proofs and audits end the job.

Each Lean process has a 45 second timeout. `SPOCK_SOURCE_TIMEOUT_MS`
can reduce the per-phase timeout for individual jobs. Shared compilation,
proposal and audit have 4096 MiB each. Verification uses the canonical
finite replay budget of 8192 MiB. `Verify.lean` proves `SourceDraft.Claim`
with the canonical reader, ordered scope and pending obligations. It reads
the proposed witness as data and has no search imports.
`Audit.lean` re-reads the inputs, checks the imported theorem against them,
reconstructs the evidence, checks engine dependencies and excludes legacy
imports, search dependencies and nonstandard axioms. Only a successful
audit with matching inputs and packet can release a conclusion.

## Reproduce the corpus check

Run `just corpus BINARY OUT` here with an absolute path to a feature-enabled
binary and a fresh output directory. The recipe needs Python 3.10 or newer,
elan and the checkout toolchain. It builds its own caches. The optional
third and fourth arguments set cold and remaining-corpus worker counts.
Use 1 for both on a small machine.

* The [census](../census/unified/unified.tsv) supplies 294 unique file and
  model pairs. The [review ledger](../review/outcomes.tsv) supplies expected
  results for 47. Only the harness reads these tables. Every invocation
  explicitly consents to state safety projections.
* The default cold run uses seven workers, a separate empty home per model
  and a complete library rebuild. Cold refers to the CLI cache. OS file
  caches can remain warm. The warm run prebuilds the library once, then
  measures the same 47 serially. The remaining 247 use a separate warmed
  library with two workers. Timing starts before launching the CLI and ends
  after process exit. The report uses nearest-rank p50 and p95.
* The harness checks unsigned JSON and exit status, rejects diagnostics on
  stderr, compares dispositions, ordered omissions, pending targets and
  mappings, and checks trace lengths and diagnoses for refutations. It
  requires exact cold/warm result equality and checks the profile input
  hashes. The three JSONL files preserve raw results. [corpus.tsv](corpus.tsv)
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
module return unverified. The audit rejects a changed witness and a
transplant of the two-process theorem, candidate and packet into the
one-process job. No control issues a receipt.

## Measured results

The debug CLI with Lean 4.37.0 matched all 47 reviewed outcomes on both
cold and warm runs. All 33 pinned inputs matched the checkout. The harness
observed 294 distinct identities across 165 model-bearing files with no
panic, silent suite fallback or receipt. The remaining corpus file,
`examples/effects/ring_spec.spock`, declares no model. Only the 47 reviewed identities enter the
latency percentiles.

| Cohort | Full safe | Projected safe | Full refuted | Projected refuted | Unverified |
| --- | ---: | ---: | ---: | ---: | ---: |
| Review ledger | 10 | 32 | 2 | 3 | 0 |
| Other identities | 0 | 2 | 0 | 0 | 245 |
| Total | 10 | 34 | 2 | 3 | 245 |

Induction proved 23 safe and finite replay proved 21 safe and 5 violations.
The two additional projected results are `ddmin_protocol_tight` and
`ddmin_protocol_singleton` in `spock/specs/ddmin.spock`. Both exclude
`step_properties@7`. Neither discharges the step property. The
245 unverified identities comprise 212 source refusals, 28 unsupported
constructs, 3 state limits and 2 timeouts (`pcr_product::five` and
`real_time_hour_clock::mc`).

| Cache | p50 seconds | p95 seconds |
| --- | ---: | ---: |
| Cold | 74.912 | 100.441 |
| Warm | 3.479 | 22.334 |

The warm median exceeded the 2.5 second target. Measurements include
process startup and fresh proof and audit work on a shared host.
The cold batch overlapped the controls and the remaining-corpus batch.
The warm cohort ran serially after those batches finished. The initial
4 GiB trial left five `history_idioms` jobs unverified. The table uses
the complete rerun with 8 GiB for verification.

Every successful job requires the shared `auditBound` gate. The two
`lost_update` roots each used 5,733 constants and the projected
`fair_recovery::unfair_parking` root used 5,800. All three imported
1,150 modules, with zero legacy constants and imports and only
`propext`, `Classical.choice` and `Quot.sound`.
