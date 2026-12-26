# Why 26 partial certificates had no recorded reason

[Baseline 51970964382](https://github.com/vrai-lang/vrai/actions/runs/51970964382)
ran at `603c8e3bb1026f0b1552abc9135b9729c8922f15`. All 26 requests grouped as
“no reason recorded” had a projection. That is a successful proof about part of
a model. The receipt names the settings left out in `scope`. The old attempt
logger copied the optional refusal field `reason`, defaulting to `-`. The queue
groups by model and request digest and looks at the last two attempt reasons.
It could not distinguish these projections.

I replayed the same 26 file and model pairs with the hosted baseline profile on
Linux at `c2db710d0b701db841e421ba3ab3f3ea699bb2c7`. The specs were unchanged.
Eight request digests changed, so the comparison uses the source pairs.
All 24 open results already had a nonblank reason in the last two attempts.
The projection logger in
[#944](https://github.com/vrai-lang/vrai/pull/944) already records the omitted
settings and selector notes. One subsequent route could still disappear. The
fair progress selector ran after safety induction, then discarded its temporary
log. A reader refusal, a failed receipt check or a Full proof could all look like
the earlier safety projection. The attempt log now records that route separately
and names the source form behind unsupported occurrences when available.
A note is diagnostic only. It cannot change the receipt or the selected result.

## Outcomes by cause

Each name denotes a file under `spock/specs` and a model. The initial replay
gave 20 projections, two refutations and four unverified results. These are
observations of the experimental command.

| Requests | What happened in the replay |
| --- | --- |
| `acp_nb::all_abort`, `acp_nb::all_commit` | **Refuted** on main. [#975](https://github.com/vrai-lang/vrai/pull/975) checks the engine's violating loop under expanded fairness. |
| `binary_search::five_values`, `cf1s_folklore::four_procs`, `coffee_can::thousand_beans`, `coffee_can::three_thousand_beans` | **Unverified** on the first replay. Safety induction left properties and fairness open. Progress reached a stale source digest for `V11Temporal.lean` in the progress manifest. [#989](https://github.com/vrai-lang/vrai/pull/989) repaired it on main. |
| `ab_correctness::two_data`, `acp_sb::three_participants`, `ewd998::small` | Only fairness was open. [#983](https://github.com/vrai-lang/vrai/pull/983) subsequently reported Full for the first by checking continuation from all 20 states. The other two went through induction past the finite replay limit. |
| `replicated_log::effectively_false_a`, `replicated_log::mc`, `replicated_log::effectively_false_b`, `replicated_log::exec_fair` | The first pair quantifies over writes and the second over executions. Each antecedent reads two states under a binder in `eventually(always(...))`. The constrained reader expands only state predicates under binders. The 1,363 states also exceed its 512-state search. |
| `inner_sequential::mc`, `async_termination_detection::four` | The constrained closures have 3,528 and 4,097 states respectively, beyond the 512-state temporal search. |
| `alternating_bit::two_data` | The 240 states fit. The constrained response proof needs 4,308 arcs and a fair refinement is pending. [#981](https://github.com/vrai-lang/vrai/pull/981) handles constrained responses separately. |
| `ewd998::small_live`, `ewd998::four` | The ranking proof covers the liveness property. The ranking for the fair refinement remains open. |
| `fair_recovery::fair`, `fair_recovery::unfair_parking` | Both ask for `possibly_fair`. The engine adapter excludes this operator from branching evidence. The first use is under `within`. |
| `write_through_cache::live` | Both fair refinements are pending. The finite route has 5,196 states, above 512. |
| `internal_memory::live` | A quantified response is followed by a function returning `Fairness` in `properties`. The latter is outside the temporal reader. There are also 4,408 states, above 512. |
| `readers_writers::three` | 21,527 states exceed finite replay. Safety induction leaves quantified recurrence and fairness with binders open. |
| `token_ring::six` | Safety induction leaves eventual stability, `eventually(always(...))`, open. |
| `hour_clock::live`, `simple_allocator::three_clients` | Tracking all recurrence or response obligations at once needs at least 49,140 and 25,200 arcs respectively for the largest products. Both exceed 1,250. |

## After the manifest repair

I rechecked the four stale-manifest requests on clean main at
`280f0ff5c69e2c6d974f3a0cf6cb2ec50174cf14`. Both `coffee_can` requests and
`cf1s_folklore::four_procs` returned Full `ProgressStatementV11.Claim` receipts.
All three attempt logs stopped at the earlier safety projection. In a separate
run with the logger on the isolated manifest fix (`25f0f48ae`), each final log
entry matched its Full receipt.

`binary_search::five_values` was unverified on the clean main replay. The
proposer's writer stopped for memory after 41 CPU seconds. The writer using
declared invariants reached 600 CPU seconds. The finite closure exceeds 10,000
states. The isolated manifest fix with the logger gave a Full progress receipt
for this request too. That run predates the symbolic evaluator changes in
[#987](https://github.com/vrai-lang/vrai/pull/987). These runs do not isolate
the cause of that difference. None of the four is a coverage gain here.

## Independent responses and recurrences

The finite behavior route can check each conjunct of a state-based response
or recurrence separately when a lower bound on the whole product already exceeds
the limit. This also handles a universal quantifier expanded by the reader.
Each conjunct goes through `proves` with its original atoms and the same state
table and fairness. The kernel checks
that every predicate and fairness action has a value at every reachable state,
checks fair continuation, and demands exactly one product per conjunct in
source order. Each product must rule out every fair counterexample. The
original property occurrence is the unit of proof. No prefix earns credit.
The sum of arcs across products must fit the original budget.

On `hour_clock::live`, all twelve recurrences of `all_times` passed the
existing audit. Each used 46 arcs, for 552 in total. The resulting
`BehaviorStatementV11.Claim` closes `properties@3[1]`. The first property,
`always_tick`, compares two consecutive states and stays open. The model
remains projected. This is one more checked property and zero new Full models.

On `simple_allocator::three_clients`, even the separate products exceed the
limit. Selection stopped as soon as it had seen at least 2,680 arcs for
`clients_will_return`, 3,696 for `clients_will_obtain` and 3,338 for
`inf_often_satisfied`. These are lower bounds. All three remain open.

## Controls

The CLI recipe `exercise-some` includes `bound_properties`, `projection_reasons`
and `fair_progress`. A ten-part recurrence previously projected on two states
now verifies in full. Removing the final product fails kernel replay. A false
last instance produces a checked loop, and the same recurrence on a longer
cycle stays projected when the combined cost is too high. In a mixed case,
a quantified response closes beside an open step predicate. The routing tests
reject a stale progress receipt. The log keeps the outcome of the
separate progress check even when the command returns an earlier projection.
