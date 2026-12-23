# Unified source safety census

Run `just cold OUT LANE LEAN DUMP` here with a fresh absolute output root,
the serial Lean guard, Lean 4.37.0 and the surface AST exporter. To reuse
a frozen map-induction build, run the [integrated recipe](../integrated/)
in `OUT/induction` first, then `just finish OUT LANE LEAN DUMP`. The output
is `OUT/unified.tsv`. The consumer is experimental source safety proof
selection. This census issues no certificates.

The integrated run checks source and export hashes, scans the 294 ordered
identities and runs kernel induction on every admitted selection. Its
independent stock ledger replay remains a separate result. The module
checks reuse the integrated library and verify the constructor cases
against the same scan. The finite run rebuilds its own library and
re-exports all 166 files. We check graph bytes across runs and schedule
every fresh loaded selection, including induction refusals. The [finite
runner](../../finite/run.py) supplies the same candidate search, replay,
corruption controls, time limits and audit as its standalone run.
The checked-in earlier results only supply test inputs.

## Reading the table

* `stage` distinguishes frontend refusal, source load gap, successful
  load with refused induction extraction, and extraction admission.
  `reason` records the scan diagnostic or dispatch selection.
* `induction_outcome` separates canonical source safety from safety after
  match elaboration. The latter requires a correspondence theorem before
  it can contribute a canonical verdict on its own.
* `finite_attempt` distinguishes unsupported operations and exhausted
  resources from verified results. Closure and refutation columns are
  mutually exclusive. A dash means no evidence in that column.
* `full` means state safety on the canonical selection after linking and
  composition with no excluded entries. `projected` includes metadata-only
  exclusions. `exclusions` retains the canonical indices. An excluded
  temporal request, step property or fairness condition receives no
  verdict. Requests on inputs that did not load are unassessed.
  Neither engine uses an expectation as proof or counterexample evidence.
* `overlap` records dual evidence, including the independent supplied
  trace and the finite search replay. Count only `distinct_canonical_outcome`
  for the union, grouped by `safety_scope`. An elaborated safety proof
  conflicting with a refutation also blocks publication. Identity,
  graph, exclusion or scope drift, unexpected job failures and conflicting
  verdicts abort the run before the unified table is written.
* `induction_ms` and `independent_replay_ms` are Lean theorem times.
  Finite search, replay and audit are process times. Proof and control
  times are included in replay. `finite_case` indexes the full corpus
  from zero and identifies the directory under `OUT/finite`. The state
  count measures a candidate closure or the states in a trace.
  Search is bounded to 512, with 15/30/8 second search/replay/audit
  limits. See `finite_detail` for the diagnostic or resource boundary.

## CP3 measurement

[The 294 rows](unified.tsv) combine 00b5cac97, e8d89a4f4 and f2cd71973.
This run reused the frozen map-induction dependencies and rebuilt the
integrated modules, resolver controls and finite library. All 50 previously
loaded identities kept their induction results and exclusions. Sixteen
constructor refusals moved to unresolved model entries (12), record types
(3) or constraints (1). There are 115 frontend refusals and 129 load gaps.

| Evidence | Full | Projected | Total |
| --- | ---: | ---: | ---: |
| Canonical induction | 4 | 3 | 7 |
| Elaboration only | 1 | 15 | 16 |
| Finite closure | 5 | 5 | 10 |
| Finite refutation | 2 | 1 | 3 |
| Both canonical induction and closure | 4 | 3 | 7 |
| Both supplied and searched trace | 0 | 1 | 1 |
| Distinct canonical safety or violation | 7 | 6 | 13 |

The finite engine adds safety for lost_update::one_proc,
ab_correctness::two_data and pcr_clean::five. It adds counterexamples for
die_hard::die_hard and lost_update::two_procs. stock_ledger::lost_unit
remains unresolved by induction and has two checked replays. No verdict
conflicts occurred. Among 23 loaded identities with excluded temporal
requests, only hour_clock::live has canonical state safety. Zero temporal
requests were proved or refuted.

Of the 37 other loads, 16 have only an elaboration proof, 20 are unsupported
by both engines and two_phase_btm::three_rms hit the 512-state limit.
All 50 finite outcomes, scopes, exclusions and diagnostics matched the
earlier finite measurement. Six accounting tests passed.

All 104 audited roots used only propext, Classical.choice and Quot.sound
and had zero legacy constants and zero legacy imports. Audit evidence in OUT
covers 50 integrated roots in `induction/Audit.log`, 28 resolver roots in
`modules/src/KernelAudit.log` and 13 verified results plus 13 corruption
controls in `finite/case*/Audit.log`. Each finite result used 5355 constants
and 1117 imports. Each finite control used 5280 constants and 1117 imports.
