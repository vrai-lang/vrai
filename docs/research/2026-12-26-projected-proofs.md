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

## Update after run 51970964382

Of 294 requests at `603c8e3bb`, 47 had projected proofs in
[run 51970964382](https://github.com/vrai-lang/vrai/actions/runs/51970964382).
Exactly 28 omitted only `properties` and `fairness`. This groups whole requests by the
source declarations, including inherited settings. “Family” means the source quantifies
over the fair actions. Some families also have individual actions.

| Requests | Property | Fairness | Models |
| ---: | --- | --- | --- |
| 3 | Recurrence per actor | Strong family on the first, weak families on the others | `dining_philosophers::five`, `dining_philosophers_pcal::five`, `readers_writers::three` |
| 3 | Response per actor or message | Mixed weak and strong families on the first, weak families on the others | `elevator::liveness_medium`, `flash_with_mutex::live`, `single_lane_bridge::two_each_way` |
| 2 | Response and recurrence | Weak family on the first, mixed families on the second | `scheduling_allocator::three_clients`, `simple_allocator::three_clients` |
| 1 | Response and a fairness-valued property | Weak family | `internal_memory::live` |
| 3 | Eventual decisions | Weak participant family and coordinator | `acp_nb::all_abort`, `acp_nb::all_commit`, `acp_nb::two_participants` |
| 4 | Eventuality, including conditional goals and a conditional invariant in CF1S | One weak action | `binary_search::five_values`, `cf1s_folklore::four_procs`, `coffee_can::thousand_beans`, `coffee_can::three_thousand_beans` |
| 1 | Stabilization | One weak action | `token_ring::six` |
| 3 | Constrained response, also preservation on the first | Individual weak actions, a weak family on the second | `async_termination_detection::four`, `inner_sequential::mc`, `tcp::two_peers` |
| 1 | Constrained stabilization | Weak families | `disruptor_spmc::spmc` |
| 5 | Constrained recurrence conditional on stabilization of a step predicate | Weak families | `crdt::mc`, `replicated_log::effectively_false_a`, `replicated_log::effectively_false_b`, `replicated_log::exec_fair`, `replicated_log::mc` |
| 1 | Bounded branching | Two weak actions | `fair_recovery::fair` |
| 1 | Recurrence of a step predicate and of state predicates | One weak action | `hour_clock::live` |

The first eight requests share a proof rule. Every conjunct has an outer `always`
after expanding `leads_to`. Its body must hold on every suffix of every fair behavior.
Checking a separate product from every reachable state for each body avoids the
exponential product of independent obligations. The source still determines the
entire list, the predicates and the fairness. The products share one arc budget per
property. Only the two dining requests (58 and 67 states) and the simple allocator
(400 states) fit the 512-state search bound. The other five have 1,690 to 21,527 states.

The experimental command (`just corpus-compare` on these three requests) returned
`BehaviorStatementV11.Claim` for each. The ordinary check agreed on all three.

| Request | Change from the run |
| --- | --- |
| `dining_philosophers::five` | Full. In addition to `no_livelock`, the checker proves `no_starvation` for all five philosophers under strong fairness. |
| `dining_philosophers_pcal::five` | Full. The checker proves `nobody_starves` for all five under weak fairness. Repeated actions with the same destination and fairness marks share a search arc. Replay checks every step. |
| `simple_allocator::three_clients` | Still projected. The checker proves `clients_will_return`. The products for `clients_will_obtain` and `inf_often_satisfied` exceed the arc budget. The result retains both `fairness@4` and `properties@6` as omissions. |

### Grouping states for response proofs

Five of the requests above require a one-state response under a family of
fair actions. The experimental selector can group states separately for each
conjunct. The following sizes are from search alone. The kernel still needs
a proof for every state of the original model.

| Request | Concrete states | Product arcs by source property after grouping |
| --- | ---: | --- |
| `simple_allocator::three_clients` | 400 | 3, 150, 75 |
| `scheduling_allocator::three_clients` | 1,690 | 3, 441, 918 |
| `single_lane_bridge::two_each_way` | 3,605 | 20, 324 |
| `elevator::liveness_medium` | 4,122 | 178, 466 |
| `flash_with_mutex::live` | 8,096 | 10, 16, 10, 6, 2, 1, 0, 1 |

For small graphs the selector keeps an existing proof when it fits.
In `just corpus-compare`, `simple_allocator::three_clients` now verifies
in full. The two new proofs cover `clients_will_obtain` and
`inf_often_satisfied`, and the ordinary check agrees.

On boat, direct replay and audit through `cli/check.py` also verified the
scheduling allocator, elevator and bridge in full. The corpus runner
accepted the bridge receipt and the ordinary check agreed. The default
binary reached its 8 GB memory limit on the scheduling allocator and its
600-second timeout on the bridge.

For `flash_with_mutex::live`, compiling `Subject` reached 120 CPU seconds.
The 64 subtrees and 63 intervening roots each required reading the entire
7.75 MB certificate and rebuilding its tree. Each of eight suffix proofs
also called for a separate parse of the 153 MB evidence file. Reading each
file once and sharing the literal for identical fair paths brought the
compile to 72.71 CPU seconds on boat. In isolation the first part then
passed in 99.28 CPU seconds and the last part reached the 120 CPU second
limit. The request remains unverified and earns no credit.

The `fair_response_quotient` group of `just exercise-some` checks a missing
initial state, a missing concrete row or fair path in one property, a fair
stutter that breaks a response and a quotient still too large for search.
It also checks that suffix proofs following a whole proof keep their source
indices.

### Replaying the same step across properties

Seven of the 28 requests above generate suffix proofs. The two dining
philosophers models use 16 and 32 parts respectively. All five requests in
the response table use 64. Four have more than eight states per part
and split the work further within each Lean process. The exception is
`simple_allocator::three_clients`. Only Flash had an observed timeout
in the last part.

In Flash's last part, checking the eight temporal properties alone reached
120 CPU seconds. Each product accessed the same program and fairness clauses
through a different formula, so the kernel repeatedly computed the same
successors and marked the same edges. On the last 14 states of that part,
checking the temporal properties took 27.20 CPU seconds on boat. Sharing
successor computations took 16.37 seconds. Sharing fairness marks as
well brought the time to 6.75 seconds. Lean checks by definitional equality
that the context belongs to each product. The node assignments, formulas and
emptiness proofs are still checked separately.

The driver also checks closure, step properties, refinement maps and
suffix proofs in one walk. The kernel recovers all four obligations on
the original tree. The `fair_response_quotient` exercise keeps a positive
engine answer and valid response evidence but breaks a step property only
at the wrap from the last state. The kernel must reject `Part111111`.

For `flash_with_mutex::live` the first and last modules generated by
`cli/check.py` compiled in isolation on boat as follows. Each run kept
the 120 CPU second limit per module and the same 64 parts.

| Proof module | Before (CPU seconds) | After (CPU seconds) | Peak after (MiB) |
| --- | ---: | ---: | ---: |
| `Part000000` | 99.28 | 57.66 | 2,835 |
| `Part111111` | timeout at 120 | 60.70 | 2,835 |

In `just corpus-compare`, Flash still reached the default 600-second limit
for the whole request. It remains unverified and earns no credit.
`simple_allocator::three_clients` still verified in full and agreed with
the ordinary check.
