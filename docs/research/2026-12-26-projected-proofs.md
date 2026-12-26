# The 34 unexplained projections, 26 December 2026

All 34 rows in the blank group of [run 51920697068](https://github.com/vrai-lang/vrai/actions/runs/51920697068)
at `8ed34b698` were `verified-projected`. A successful narrower proof has a scope and no refusal.
The attempt logger copied the absent refusal as a dash. Grouping those attempts by reason hid the
differences between a missing reader, an oversized search and a proof that deliberately covers only safety.

I replayed the 34 source requests locally with the hosted row runner on main at `fbe7c9914` and
rechecked the cases as main advanced. Eight already had Full proofs and six had checked
counterexamples. The experimental reader below adds two checked counterexamples, leaving 18
requests open. Each request uses the source and imports, the normal engine proposal and the
standard limits. No result updates the coverage ledger.
The state counts below come from [coverage.tsv](../../formal/experimental/f0/frontend/ledger/coverage.tsv).

[#944](https://github.com/vrai-lang/vrai/pull/944) added explanations for projected attempts.
The selector now also reports the certificate size or a lower bound when it exceeds the arc limit.
The hosted summary matches a projection by statement and omitted settings so a later attempt
with different omissions cannot supply its explanation. These diagnostics are outside the proof.

## Already decided on main

| What main can now check | Full proofs | Checked refutations |
| --- | --- | --- |
| Declared inductive predicates | `natural_stock::two_units`, `stock_ledger::conserved`, `lock_hs::two_procs` | |
| Hidden actions | `sensor_trace::hidden_samples` | |
| Probability claims with current statement pins | `retry_delivery::fair_coin`, `retrying_delivery::retry` | `retry_delivery::scheduler_can_refuse`, `retrying_delivery::may_park`, `retrying_delivery::may_lose` |
| Finite temporal certificates | `ewd840::ring_of_3`, `sync_termination_detection::seven` | |
| Replay of supplied fair loops | | `acp_nb::decision_reached_no_fault`, `acp_sb::decision_reached_no_fault`, `acp_sb::ac5` |

## Seven requests use finite binders in temporal formulas

This is the largest shared formula-reading gap among the remaining requests. Some also exceed a search
limit. The new reader shares the finite-domain expansion with the two-state reader, closes each state
predicate over its own values and keeps the property's original position. In particular,
`all i { eventually P(i) }` allows different witnesses in time for different values of `i`.
The unconstrained route keeps the old reading if it already judges a property under that fairness.
Binders around predicates of a step still need the separate history reader.

| Request | Outcome after expansion |
| --- | --- |
| `acp_nb::all_abort` | **Refuted.** In the 14-state witness, a nonfaulty participant commits and the last state repeats. |
| `acp_nb::all_commit` | **Refuted.** In the 4-state witness, a nonfaulty participant aborts and the last state repeats. |
| `alternating_bit::two_data` | **Property proved within constraints.** Both responses fit in 332 arcs. Fair refinement remains pending, so this is still a projection. |
| `inner_sequential::mc` | 3,528 constrained states exceed the 512-state temporal search limit. |
| `simple_allocator::three_clients` | The 400 states fit. The three products require at least 2,800, 25,200 and 2,800 arcs respectively, each over 1,250. |
| `hour_clock::live` | The twelve recurring values require at least 49,140 arcs. The other property reads two successive states. The separate two-state experiment checks both, outside the installed route. |
| `readers_writers::three` | 21,527 states exceed finite replay. The induction route can establish safety, but leaves the quantified recurrence open. |

Both refutations check property 0 at position 4 with all three fairness instances and no omissions.
The engine supplies a candidate. Lean rechecks the source occurrence, loop, fairness and violation.
This needs no proof over the 4,284-state closure. Neither refutation adds a Full proof.

For `alternating_bit::two_data`, expanding the binder first produced 4,308 arcs, over the 1,250 limit.
For an outer `always` the constrained checker can instead prove the body at every position of an
admitted behavior. It checks the possible failures from every state in the 240-state table, including
triggers reached after the start. The two certificates each use 166 arcs. The hosted row now closes
`properties@7[0]` under `constraints@5`. The receipt still omits `fairness@6` and `refines@8` because
the fair refinement via `State::as_correctness` is pending.

For an unconstrained conjunction of independent response or recurrence obligations, the product has a simple lower
bound. Set the inner guesses for “always not the goal” to false. The outer bodies then hold at every
state. All constant assignments to the distinct outer guesses except all true start a false product
and carry through every transition. Each needs at least one stutter arc per reachable state.
The selector can rule out a proof that exceeds the existing budget before enumerating all guesses.

## The other thirteen requests

| Obstacle | Requests |
| --- | --- |
| The engine exceeds 10,000 states. Induction proves safety and leaves the temporal obligation open. | `binary_search::five_values`, `cf1s_folklore::four_procs`, `coffee_can::thousand_beans`, `coffee_can::three_thousand_beans`, `token_ring::six` |
| The engine supplies temporal answers, but 4,097 constrained states exceed the 512-state search limit. | `async_termination_detection::four` |
| The source sets fairness without a temporal property or fair refinement for the driver to judge. A safety proof leaves fairness out. | `ab_correctness::two_data`, `acp_sb::three_participants`, `ewd998::small` |
| The ranking proof covers one liveness property. The other ranking and the fair refinement remain open. | `ewd998::small_live`, `ewd998::four` |
| The engine's source-certificate adapter excludes `possibly_fair` from branching requests. The installed reader has no such property claim. | `fair_recovery::fair`, `fair_recovery::unfair_parking` |

For `cf1s_folklore::four_procs` and `token_ring::six`, the ordinary comparison reports
`a symbolic proof that no ledger has`. This comparison gap is independent of the temporal omission.
The ledger and its comparison rules stay unchanged.

## Resource-sensitive results

Two safety results varied across machines. On `fbe7c9914`, the proposed proof of `readers_writers::three`
ran out of its 600 CPU seconds and the declared-invariant fallback reported that a guard may fault.
Another replay completed the proposed safety proof in 502 CPU seconds. For `ewd998::four` the proposed
ranking proof took 468 CPU seconds in one run. Two other runs reached both the proposal and fallback
budgets. A timeout establishes neither safety nor a violation. Neither variation earns a new proof here.
