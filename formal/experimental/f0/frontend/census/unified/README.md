# Unified source safety census

[The census](unified.tsv) covers 294 model identities in 166 unchanged
files. Of those files, 165 declare models and `effects/ring_spec.spock` declares none.
Of 84 previously initialized models, the canonical reader returned
82 contexts and refused two. **31 identities have canonical outcomes.**
Seven additional identities have graph-bound bounded-key safety proofs
under a different diagnostic relation. The two sets cover **38 distinct
identities**. No context-only result enters either total.

| Evidence | Full | Projected | Total |
| --- | ---: | ---: | ---: |
| Canonical induction | 5 | 18 | 23 |
| Canonical finite closure | 7 | 21 | 28 |
| Canonical violation | 2 | 1 | 3 |
| Induction and closure overlap | 5 | 18 | 23 |
| Distinct canonical outcomes | 9 | 22 | 31 |
| Separate graph-bound TableResult safety | 2 | 5 | 7 |
| Distinct graph-bound outcomes | 11 | 27 | 38 |

All 23 induction proofs also have a canonical finite closure. There were
zero disagreements. The three violations are `die_hard::die_hard`,
`lost_update::two_procs` and `stock_ledger::lost_unit`. The earlier independent
ledger replay corroborates the last trace. Induction remains unresolved on
that model. The replay counts once.

## What changed

The [induction engine](../induction/README.md) and the
[finite checker](../../finite/BoundCheck.lean) both bind the original graph,
model and coverage through [F0.Canonical.read](../../canonical/Canonical.lean).
The five canonical finite-only successes are `ab_correctness::two_data`,
`lost_update::one_proc`, `pcr_clean::five`, `voucher_life_cycle::three_vouchers`
and `pcr_stages::five`. The last model raises the canonical count from 30
to 31. Its 83-state closure now has a graph-bound proof. The earlier
context-only observation supplies no evidence to this join. Fairness at 6,
properties at 8 and the refinement at 9 to `pcr_clean::main` through
`State::as_clean` remain outside its state-safety verdict.

For bounded table keys, the ordinary diagnostic returns a gap. The
[bridge](../../finite/TableBridge.lean.in) proves the selected context is
unchanged by match lowering. The conclusion still uses the range-aware
diagnostic. Only `table_result_outcome` records these seven proofs. They
contribute to `distinct_graph_bound_outcome` and never by themselves to
`finite_closure_outcome` or `distinct_canonical_outcome`.

| TableResult scope | Identities |
| --- | --- |
| Full | `increment_abstract::two_threads`, `lock::two_procs` |
| Projected | `barrier::six`, `history_ghost_map::clean`, `history_ghost_map::stale`, `increment_racy::two_threads`, `peterson::two_procs` |

## Scope and incomplete results

Full means state safety or a checked failure without exclusions. Projected
includes metadata-only exclusions. The table preserves zero-based setting
positions and pending targets and mappings. Of the 84 loads, 32 exclude
temporal requests, 18 fairness and 15 step properties. All 25 refinement
requests on 22 identities remain pending, including ten on nine loaded
identities. Three proofs have pending refinements. There is no verdict on
any excluded request and no inference from `expect`.

* The expanded loader left 117 gaps and 93 refusals. The canonical reader
  additionally rejected `barriers::six` and `lock_hs::two_procs` at match
  admission. Each refusal has a kernel-checked `matchGap` theorem.
* Induction selected 24 of 82 contexts. Of the other 58, 52 have no
  supported layout and six lack an extracted transition program.
* Finite checking left 37 unsupported and seven resource-limited. Three
  searches hit the state cap, two hit recursion limits and two replays
  timed out. Candidate sizes on timeout are observations only.

## Reproduction and audit

Use absolute paths, Lean 4.37.0, the serial Lean guard and the surface AST
exporter. From this directory, `just cold OUT LANE LEAN DUMP` builds the
earlier cohort as `OUT/wave3.tsv` and runs both current engines.
`just bound OUT LEAN DUMP` resumes from that cohort and the integrated
build at `OUT/induction`. Use a fresh output location for each stage.

For this run the earlier join was rebuilt from the saved scan and engine
records and compared byte for byte with the previous census. The induction
proofs and inventories from 07ba5cc0a were reused. The finite build,
84 attempts and seven table bridges were run afresh. To repeat the join,
use `just reconcile SOURCE INDUCTION FINITE DEST` with the expanded cohort,
the two audited output directories and a fresh destination. The recipe
runs the accounting tests and checks the audit logs and witness policies
before opening the destination. A conflict, missing job, changed scope or
failed audit stops publication.

| Audited theorem roots | Count |
| --- | ---: |
| Induction safety | 23 |
| Finite verdicts, corruption controls and witness sizes | 114 |
| Canonical match refusals | 2 |
| Table composition | 7 |

Of 146 roots, 108 used only `propext`, `Classical.choice` and `Quot.sound`.
The 38 size proofs used no axioms. No legacy constants or imports appeared. This experiment
does not activate a driver or issue certificates.

The columns `stage`, `reason`, `starts`, `graph_load` and `finite_detail`
preserve the earlier source and diagnostic inputs, including the 15 cases
selected by the finite phase-a regression. Use `canonical_starts`,
`induction_input`, `finite_claim` and `bound_detail` for current results.
A dash denotes no evidence or an inapplicable field. Case IDs are zero-based.
Timings are milliseconds. Lean proof and control times are included in the
replay process time. Finite search uses a 512-state bound and 15/45/8 second
search, replay and audit budgets. Separate table bridge times are excluded.
