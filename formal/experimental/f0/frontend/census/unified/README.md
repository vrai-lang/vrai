# Unified source safety census

The [ledger](unified.tsv) contains all 294 identities from 166 pinned
exports. The expanded loader supplied 84 selections. The canonical reader
initialized 82 and proved two match refusals. **47 distinct identities
have a canonical outcome**, counting each selection once. The 23 induction
proofs agree with finite closure on every overlap.

| Evidence | Full | Projected | Total |
| --- | ---: | ---: | ---: |
| Canonical induction | 5 | 18 | 23 |
| Canonical finite closure | 10 | 32 | 42 |
| Canonical violation | 2 | 3 | 5 |
| Induction and closure overlap | 5 | 18 | 23 |
| Distinct canonical outcomes | 12 | 35 | 47 |

## Wave 5

The [canonical context](../../canonical/Canonical.lean) owns transitions,
generated predicates and diagnosis. Finite closure and induction use the
same graph, selected model, scopes, ordered starts and safety statement.
The first checkpoint preserved all 31 previous outcomes and reproved
the seven bounded-key selections directly, reaching 38 (11 full).
`table_result_outcome` is an empty historical column. The join rejects
old table claims and policies even when a witness has the right size.

| Bounded-key scope | Identities |
| --- | --- |
| Full | `increment_abstract::two_threads`, `lock::two_procs` |
| Projected | `barrier::six`, `history_ghost_map::clean`, `history_ghost_map::stale`, `increment_racy::two_threads`, `peterson::two_procs` |

Nine additional outcomes came from the [evaluator extension](../../semantics/CanonicalEval.lean).

| Selection | Canonical result | Witness states |
| --- | --- | ---: |
| history_idioms::clean | Projected safe | 53 |
| history_idioms::skip_step | Projected safe | 71 |
| history_idioms::revise_ready_step | Projected safe | 77 |
| history_idioms::ship_held_step | Projected safe | 56 |
| history_idioms::unhold_ship_step | Projected safe | 59 |
| channel::three_data | Full safe | 12 |
| order_pipeline::unchecked_discount | Projected violation | 4 |
| museum_capacity::ticketed_entry | Projected safe | 7 |
| museum_capacity::open_door | Projected violation | 4 |

The history projections exclude step properties. Both new violations
fail predicate slot zero. The other three violations remain
`die_hard::die_hard`, `lost_update::two_procs` and `stock_ledger::lost_unit`.
The last has an earlier independent trace and an unresolved induction
attempt. Neither adds an outcome.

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
* Finite checking left 28 unsupported and seven resource-limited.
  Three searches hit the state limit, two reached recursion limits and
  replays timed out on `pcr_product` and `real_time_hour_clock`.
* A remaining `require let` blocks `order_pipeline::validated_orders`
  and both Dijkstra models. The new evaluator reaches this boundary after
  nested reads and set subtraction respectively. It refuses unsupported
  pattern forms. No verdict follows from those refusals.

## Reproduction and audit

Use absolute paths, Lean 4.37.0, the Lean guard and the surface AST
exporter. Run `just cold OUT LANE LEAN DUMP` here for a fresh integrated
build and both engines. To use a prior expanded source cohort, run
`just bound OUT LEAN DUMP` with `OUT/wave3.tsv` and the integrated
library at `OUT/induction`. To check the join alone use
`just reconcile SOURCE INDUCTION FINITE DEST` with a fresh destination.

The current replay used the integrated induction library, rebuilt
the canonical consumer and all induction jobs, and ran a clean finite
build. Both engines used byte-identical canonical and frozen semantic
modules. The [canonical checks](../../canonical/README.md) separately
replayed the 50 context compatibility proofs and the remaining
initializations and refusals.

The join checks the original identity order, exclusion positions,
pending requests, replay diagnostics, proof audits and engine
consistency. The 23 induction proofs, 141 finite proof roots (verdict,
corruption control and size per job) and two match refusals have no
legacy translation or search dependencies. The only permitted axioms
are `propext`, `Classical.choice` and `Quot.sound`.

`stage`, `reason`, `starts`, `graph_load` and `finite_detail` retain the
earlier input cohort. Use `canonical_starts`, `induction_input`,
`finite_claim` and `bound_detail` for this run. A dash denotes no evidence
or an inapplicable field. Case IDs are zero-based and times are in
milliseconds. Candidate sizes on timeout are observations only.
