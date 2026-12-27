# Ranks from the source alone

`propose.py` takes a source and the name of a model, and looks for the measure that `../check.py` needs. No hand-written
proposal, hint, table or option is an input. It is untrusted: a request is won only when the kernel checks the whole `Full` claim
of `ProgressStatementV11` and the audit passes. No ledger counts it.

## First run: 1 of 18, and 1 of the 7 that could be won

This is the run before any rule was added because of a failure
([hosted](https://github.com/vrai-lang/vrai/actions/runs/51761479111), `2dc539b4d`, policy `c1bfc140a99439ee`). `measured.tsv` has every
row of it. It stays the first number, and each later one has to stand next to it.

| Requests | Result | Invariant | Region, rank, helper | Why it stayed open |
|---|---|---|---|---|
| `consensus::live` | **won** | declared | guessed: everywhere, 0, the only clause | |
| `cat::odd_boxes`, `even_boxes` | open | declared (there are none) | missing | descent: no guess of 71 falls |
| `reachable::mc` | open | declared | missing | descent, see below |
| `binary_search::five_values` | open | missing | not looked for | safety: 120 CPU s used up |
| `span_tree::five_nodes`, `span_tree_test::four_nodes` | open | missing | not looked for | safety: the writer is stuck at the domain of a choice |
| `bcast_byz::no_bcast` | open | missing | not looked for | safety: 120 CPU s used up. No rank could win it |
| `quicksort::three_values`, `yo_yo_pruning` (2) | open | missing | not looked for | no skeleton for a set or a map of integers |
| `coffee_can` (3), `ddmin` (4) | open | not looked for | not looked for | no route for step properties |

"Missing" for an invariant means that no certificate was found from the declared ones. It does not say which of the two is to
blame, the invariant or the writer.

In this run 70 of the 71 guesses for `reachable::mc` were not looked at, by a fault of the driver: a new function moved the places of
the predicates, and the two certificates did not agree. The second run has that repaired and looked at all 71.

| Run | Policy | Won | What changed |
|---|---|---|---|
| [first](https://github.com/vrai-lang/vrai/actions/runs/51761479111) | `c1bfc140a99439ee` | **1** of 7 that could be won | |
| [second](https://github.com/vrai-lang/vrai/actions/runs/51763672138) | `a8b5f10bbc3c12df` | 1 of 7 | the fault of the driver. No rule and no number |
| [third](https://github.com/vrai-lang/vrai/actions/runs/51766092966) | `9a1225230f17c64e` | 1 of 14 | step properties have a route, which adds 7 requests. No rule and no number |
| [fourth](https://github.com/vrai-lang/vrai/actions/runs/51769657795) | `b869775863a0d858` | 1 of 14 | how the driver tells faults from failed guesses, after the review of #723. No rule and no number |
| [fifth](https://github.com/vrai-lang/vrai/actions/runs/51774736011) | `5eb8059458949e82` | 1 of 14, and `reachable::mc` as **development evidence** | the rule for a growing set fires, see below. No number |

The digest binds the whole driver, so it changes with every repair of it. `policy.py`, `terms.py` and `syntax.py` are the same files in the
second, third and fourth run. In the third and fourth, each request has the same outcome, blame, number of guesses and detail.

### First look at the 7 with step properties: 0 of 7

They ran for the first time in the third run (`65fbc9b38`), with the rules of the first. All stop at safety, so no rank was looked for.

| Requests | Result | Invariant | Region, rank, helper | Why it stayed open |
|---|---|---|---|---|
| `coffee_can` (3) | open | missing | not looked for | safety: the source declares no invariant. From 100 black and 2 white beans, more than `init` allows, a step gives 101 black ones |
| `ddmin` (4) | open | missing | not looked for | safety: 120 CPU s used up. This does not say whether the declared invariants are enough |

### A rule that never fired in the first four runs

`terms.py` says that `f: self.f | e` suggests how many elements are not in `self.f`. It looked for an operator `BitOr`, and the syntax tree calls it
`Union`, so the rule gave no guess in the runs one to four. It was repaired after its failure on `reachable::mc` had been seen. So whatever it
adds to a later run is development evidence and no clean result.

That is `reachable::mc`, won in the fifth run at the 72nd guess with `16 * (nodes not marked) + nodes to visit`. Its invariant is declared. The
region, the rank and the helper are guessed. No other request changed.

## The policy

Every number is in `policy.py`, the same for each request, and `DIGEST` binds the files that decide.

1. The declared invariants, as they are.
2. Try an immediate proof first. Every start, or every triggering state for a recurring obligation, must
   already be at the goal if its premise holds. Otherwise try ranks over the whole invariant.
   For a conditional eventuality or `leads_to`, also try its premise. For an inline atom the writer
   copies the predicate body from that property's table. Both the predicate and the proposed region
   take the state in variable 0. Calls in the body must still link in the hint.
3. The rank is zero, then each quantity that the guards and updates suggest, then sums of two of them (`terms.py` has the rules). With the
   weight 16 the sum is an ordered pair: the second quantity may rise by up to 15 when the first one falls.
4. For each rank and region, try each clause of the fairness. When rank zero fails enabledness, drop that clause
   only for that region.

The search follows calls on `self`, copies made by updating a record and results of actions that
return the state type. A guard or update in the callee suggests a quantity on the **original** state.
The kernel still checks the entire transition. In [the batch control](controls/batch.spock), marking
the batch before finishing one item hides the decrement behind a second call. Allowing refills
breaks the proof even though individual items still finish.

After trying rank zero with all helpers, try each strong clause with each other clause as in
[intermittent enablement](../README.md#intermittent-enablement). Each pair is one guess under the
same search budget. A success with just this rule is reported as `helper=window` with no rank or
region. A proof using both rules for different duties reports `helper=mixed`.

The premise is a guess. The writer links the predicates of the selected property and conjunct in the proposed program.
The kernel checks entry against the original formula at starts for an implication, or at every invariant state for
`leads_to`. Every step before the goal must either reach it or preserve the region and the rank order. A premise that
can become false before the goal may fail this check even when the property is true.

In [the timer control](controls/parked.spock), the first inline predicate of one property asks whether
the timer is running and the first of another asks whether it is parked. The two slots have the same
number. Both proofs must work together. A timer that can pause before finishing breaks the response.

A branch that rational arithmetic leaves open may be impossible over the integers. For instance, a terminal state
can force twice a quotient to be one. After other attempts fail, `ProgressSplit.lean` uses the interval bounds of
`SymSpan` to suggest a question of the form `x ≤ n`. The writer must find an ordinary refutation on each side.
The intervals themselves are never proof evidence. The checker and the certificate language stay the same.

No state is listed or sampled by the rank search. `propose.py` says what each `blame` means.

For a companion `p ==> always(q)`, [ProgressGuardHint.lean](../ProgressGuardHint.lean) looks for a separate
invariant. It follows `init` symbolically, splits on `p`, and records possible values of each state component
independently on the qualifying branches. It follows `next` on this product, widening each component until they
stop changing. A finite component can gain values. An integer can keep a single constant or widen to the original
domain. This forgets correlations and can lose a proof. Only a fresh check of the start, step and goal certificates
can establish the result.

## With invariants from the proposer

Safety stops most requests before a rank is looked for. `proposed.py` is the same search, but where the declared invariants are not enough it
asks the proposer of `v11_sym/auto`. That gives invariants and a split of the state, and the ranks are looked for with those. The step
properties have to be covered, as before.

This runs on the ten requests of the 14 that stop at safety: `coffee_can` (3), `ddmin` (4), `binary_search`, `span_tree` and `span_tree_test`.
The proposer or its author had seen the first eight before it was measured, and the failures of all ten have been read here. Each result is
**development evidence** and none is a clean one.

**The proposer alone**, at `cdcbc7d37`, where it was frozen ([hosted](https://github.com/vrai-lang/vrai/actions/runs/51778507734), policy `f28a1b87135e5e89`):

| Requests | Outcome | Scope | Why |
|---|---|---|---|
| `coffee_can` (3) | safe | projected: without fairness and properties. The step properties are covered | two invariants from the init rule: at least 1 bean and at most `MAX_BEAN_COUNT` |
| `ddmin` (4) | open | | one call of the writer reached its 60 CPU s. It had the endless loop described under Next, also with the split of the proposer |
| `binary_search::five_values` | open | | the start does not fit the cells of the state |

**Expected of the search with it**, written before its first hosted run: 0 of 8. In `coffee_can` the first property should get a rank, and the
second should not. It says which color the last bean has if the number of white beans is even, and which if it is odd. The region is the
whole invariant, so it also has the states of the other case, where the goal never comes. That needs a smaller region and no other rank.

**Found: 0 of 8**, for the expected reasons ([hosted](https://github.com/vrai-lang/vrai/actions/runs/51780083064), `bd34ed061`, policy `d7d22db492f6dd8c`, with
the frozen proposer). `proposed.tsv` has every row.

**Expected of `span_tree::five_nodes` and `span_tree_test::four_nodes`**, written before their first run with the proposer: both stay open at
safety. Their state where nothing can change has to be a spanning tree, which needs a relation between the distance of a node and that of
its `mom`. And the writer was stuck at the domain of the choice of a distance, which an invariant does not repair.

**All ten with the merged proposer: safety for 3, and 0 of 10 won** ([hosted](https://github.com/vrai-lang/vrai/actions/runs/51788960567), `adc54bfe6`, policy `94df5af1f9a49925`,
proposer `9582f23a355bab72`):

| Requests | Safety | First reason to stop | What is missing |
|---|---|---|---|
| `coffee_can` (3) | proposed: at least 1 bean and at most `MAX_BEAN_COUNT`, both from the init rule | enabledness, after 3 guesses. The first property has a rank, the second has none | a region for each case of the second property |
| `ddmin` (4) | open | the start: `best` holds 0, and the writer has cells for integers from 1 | a cell for 0. No rule of the proposer |
| `binary_search::five_values` | open | the start: the proposer splits with `seq=4`, the longest sequence among the 513 states that it sampled. The source has sequences of up to 8 | the length from the source and not from the states seen |
| `span_tree::five_nodes`, `span_tree_test::four_nodes` | open | a step: the writer is stuck at the choice of a distance from a range whose two ends are parts of the state. Then the proposer adds clauses until its 120 CPU s are used up | a split for such a choice. No upper bound for `dist` is known where it stops. Whether one is enough was not tried |

"Safety" here means that the certificate writer closed it. This search asks the kernel only when there is a rank, and none of these has one. For `coffee_can` the kernel did check the same claim with the frozen proposer, see above. A
[run](https://github.com/vrai-lang/vrai/actions/runs/51786082650) before the repair of the writer (`64a2fbb66`, policy `487c54b9ecd18253`) gave the same for all but `ddmin`, which used up its time there.
A [later run](https://github.com/vrai-lang/vrai/actions/runs/51791636185) (`023408983`, policy `82298557c6833c8a`, proposer `0938fe185646d687`) gave the same for all ten. Main's faster
writer and a repair of the driver had changed both digests. No rule and no number changed.

## Conditional properties beyond the search limit

On `a3505ae60`, four large requests that combine eventualities with other temporal obligations stopped at the
progress reader. In a separate safety probe, the automatic proposer (`38fe1f269bf1f7fd`) supplied an invariant
for only `cf1s_folklore::four_procs`. The writer could check the action and the atoms but had no rule for the
first conditional invariant.

With the same safety proposer, `just proposed` now proves the full request in one guess (policy
`a2d1cacf97aee0cd`). On the starts satisfying the first premise the second invariant preserves the allowed
statuses. On the starts satisfying the other premise the eventuality holds immediately. This proof does not
require a rank. Fair continuation and absence of faults are still checked. Spock agreed after visiting 2,057,174
states. No property, invariant or proof was supplied by hand. This is development evidence only.

## Beyond the temporal search limit

At `dba82111f`, Spock saw more than 512 distinct states for 51 of the 84 entries of [requests.tsv](../requests.tsv).
This is the cutoff for the positive finite search (`Select.searchable`), separate from the 10,000-state replay limit.
The survey stopped Spock at 513 distinct states, which a batch of starts or successors can overshoot. The remaining
33 did not cross the cutoff. For the 51 above it, [the ledger on that base](../../ledger/coverage.tsv) recorded
30 unverified and 21 verified only under a projection. Its state column establishes that 18 exceeded 10,000,
24 were within 10,000, and the remaining nine have no exact count or a smaller lower bound. Some requests
have counterexamples, multiple obstacles or other proof routes. Here is the first answer from the progress reader.

| Requests | Reader result | Source and model |
|---:|---|---|
| 6 | a part of a property has no rule | `aba_asyn_byz::four`, `bcast_byz::four`, `cf1s_folklore::four_procs`, `mc_reachability::graph_7`, `nbacg_guer01::three`, `token_ring::six` |
| 15 | a property or the fairness is not judged | `acp_nb::two_participants`, `acp_nb::all_commit`, `acp_nb::all_abort`, `acp_nb::decision_reached_no_fault`, `acp_sb::valid`, `acp_sb::decision_reached_no_fault`, `acp_sb::ac5`, `bcast_folklore::four`, `dijkstra_mutex::three`, `elevator::liveness_medium`, `elevator::liveness_large`, `flash_with_mutex::live`, `readers_writers::three`, `scheduling_allocator::three_clients`, `single_lane_bridge::two_each_way` |
| 16 | no route for constraints | `async_termination_detection::four`, `crdt::mc`, `disruptor_mpmc::mpmc_liveliness`, `disruptor_spmc::spmc`, `ewd687a::mc`, `huang::five`, `inner_sequential::mc`, `replicated_log::mc`, `replicated_log::exec_fair`, `replicated_log::stuttering`, `replicated_log::insufficiently_fair_a`, `replicated_log::insufficiently_fair_b`, `replicated_log::insufficiently_fair_c`, `replicated_log::effectively_false_a`, `replicated_log::effectively_false_b`, `tcp::two_peers` |
| 8 | eligible | `binary_search::five_values`, `coffee_can::hundred_beans`, `coffee_can::thousand_beans`, `coffee_can::three_thousand_beans`, `quicksort::three_values`, `span_tree::five_nodes`, `span_tree_test::four_nodes`, `yo_yo_pruning::all_graphs` |
| 5 | no route for refinements | `ewd998::small_live`, `ewd998::four`, `ewd998::five`, `ewd998::six`, `tlcmc::graph_7` |
| 1 | uncaught exception: load: invalid or unsupported: properties | `internal_memory::live` |

Among the eight eligible requests, `just proposed` on that base (policy `a92fbe3f2b4f27f6`, safety proposer
`643a1e4168b7d9f4`) already proved `binary_search::five_values` in 21 guesses. Both spanning trees exhausted the
120 CPU seconds for proposing invariants. The three cans got the two bounds on their total from the init rule.
Each stopped at guess three. The first property had a rank, but each half of the second one also had to make progress
from a terminal state of the opposite parity. There the fair action cannot make a change. A separate `just auto`
probe with the new search confirmed the two remaining requests still stop before any rank is tried. The safety
writer has no skeleton for `s.u` in quicksort or `s.incoming[0]` in yo_yo_pruning.

With the premise search and checked integer splits, `just proposed` proved all three cans in eight guesses each
(policy `ad25df5fc3ace725`, same safety proposer). Each `Full` claim covers both temporal properties under weak
fairness and both step properties. Spock checked all three to completion without the survey cutoff. It reported
success at 5,150, 501,500 and 4,504,500 distinct states, respectively. These are **development results**.
The earlier hand proof in `CoffeeCan.lean` and the proposals in `targets.tsv` play no part in the search.

The first replay of the larger cases exposed a separate issue in writing a certificate. A tree above the piece
weight can have no detachable subtrees. In that case the writer now requests a check of the whole root, as it
already does for a small certificate. Without a piece to check, the driver failed while joining an empty list.

### One policy for mixed properties

The integrated search (`2c4fd027be9d96c4`, safety proposer `38fe1f269bf1f7fd`) tries the goal
at entry before considering a rank. A property may use different rules at different conjuncts.
The same search and replay budgets apply to the whole request.

| Request | Guesses in `just proposed` | What the kernel checks |
| --- | ---: | --- |
| `coffee_can`, all three sizes | 11 each | ranks for the two parities and termination, plus both step properties |
| `cf1s_folklore::four_procs` | 1 | conditional invariant and goal at entry |
| `binary_search::five_values` | 22 | a rank on the full invariant, already provable at baseline |
| `tide_ferry::recurring_windows` | 4 | a recurring opportunity for a strongly fair action |
| `tide_ferry::windows_missed` | 8 | no proof found, Spock refutes this weaker variant |

Of the 51 requests above the temporal cutoff, five have a checked proof here. Four are new
relative to the baseline. Both ferry requests have just three states. They exercise the rule
outside the large cohort. No proof here is counted in the ledger.

In the large cohort, 46 requests still stop before rank search. Of the six formerly missing
a rule, three still need one (`eventually(always(...))` or a premise about a whole behavior).
Two now reach safety. A predicate is lost in `aba_asyn_byz`, and on this run the safety
proposer's writer timed out in `bcast_byz`. The other 41 are the original 16 constrained,
15 unjudged, five refining and one load failure, plus two missing skeletons and the two
spanning trees. The latter still exhaust safety discovery. Each request uses its own source
and imports. No per-model Lean, hint or supplied rank enters the search.

### What lies behind the reader refusals

For ten of the fifteen requests where the reader could not judge the fairness or a property, a separate
probe asked the invariant proposer (`38fe1f269bf1f7fd`) about safety alone. It did not run the kernel.
The other five are additional selections in the two `acp` files. These results apply only to the ten probed.

| Proposer result | Requests |
| --- | --- |
| 128 clauses exhausted | `acp_nb::two_participants` |
| 120 CPU seconds exhausted | `acp_sb::valid`, `scheduling_allocator::three_clients`, `flash_with_mutex::live`, `bcast_folklore::four` |
| A predicate was lost | `dijkstra_mutex::three` |
| No witness for the step or predecessor | `single_lane_bridge::two_each_way`, `elevator::liveness_medium`, `elevator::liveness_large` |
| Candidate from a declared invariant and absence of repeats | `readers_writers::three` |

Spock checked `readers_writers::three` on 21,527 states. Its four recurring duties per actor and the
fairness of each actor's requests use binders. The existing progress claim requires `answers` to read them all.
The safety proposal alone cannot supply those duties.

### Selecting both claims from the source

At `692061df5`, [`just fair`](../README.md#checking-a-request-from-source) ran on the same 51
requests in two batches, with policy `d27a47167fadf920` and safety proposer `38fe1f269bf1f7fd`.
It recovered the five `Full` proofs above and separately checked [`Filter.Claim`](FILTERED.md)
for `async_termination_detection::four` under its state constraint. The latter covers the
properties and fair continuation even though the safety claim omits fairness and properties.
These are development results. Neither claim earns credit here.

The other 45 stayed open. These are the first failures in this run.

| Requests | Reason |
| ---: | --- |
| 15 | On unconstrained requests the reader could not judge a property or the fairness. |
| 15 | Of the constrained requests, 12 had unreadable obligations, one lacked a state shape, one lacked a single fairness clause and one failed to prove that the constraint admits every fair change. |
| 5 | The request includes a refinement. |
| 3 | No rule for eventual permanence or a premise about a behavior. |
| 1 | The property could not be loaded. |
| 2 | No state shape for a collection. |
| 3 | Safety lost a predicate or exhausted the writer budget. |
| 1 | `bcast_byz::four` reached descent this time. The zero rank failed enabledness and the search found no other rank. |

## Controls

`controls.py` has two models that the policy must win, and breaks each in three places: no fairness, fairness only of an action that
helps nobody, and a step that raises the rank. The same policy must find nothing, and the kernel proves that the source has no claim.
It also changes every name and the path of the two models and asks for the same guesses. They were written for this, so they are
no evidence of coverage.

`rules.spock` has a small model for each rule of `terms.py` and for each weight of a pair. The rule has to suggest the quantity that the
model names, and the search has to end with it. The writer decides that, without the kernel. Each row of the table in `terms.py` has to
have a model there.

Three more are about the driver. A source that cannot be read is an open row, and the requests after it still run. A file that an earlier
attempt left says nothing about the next one. A duty that had its measure and fails again is a fault of the writer and no failed guess.

```
just auto BUILD OUT LEAN DUMP WRITER [PATH.spock::model ...]
just auto-controls BUILD OUT LEAN DUMP WRITER
just proposed BUILD OUT LEAN DUMP WRITER [PATH.spock::model ...]
```

`just auto-controls` exercises the rules together in [service.spock](controls/service.spock).
A prepaid order must stay prepaid and eventually finish. Maintenance must occur even though
the line can restart between opportunities. All three obligations belong to one property.
Forgetting payment, weakening the fairness of maintenance or omitting the fairness of production
must each leave a fair counterexample. The fixtures earn no coverage.

`just auto-controls` includes a dispatch label that disappears in transit. An intact parcel with the label at dispatch
must stay intact, and the delivery itself needs weak fairness. Losing the guarantee after the label disappears, a
wrong label at dispatch, or asking for damage that never comes must give fair counterexamples. Replaying the
conditional goal on the whole invariant must fail in the kernel.

`just auto-controls` also runs the queue without its hand-written proposal, a timer that only has to finish if it
starts unparked, and a counter that moves in strides of three. Abandoning a customer, parking the timer early or
taking a shorter stride must lose the proof. The kernel checks a fair counterexample in each case, as it does for a
blocked server, a growing queue and missing fairness.

`proposed.py` starts with controls of its own on `controls/short.spock`, whose declared invariants are not enough. It is open without the
proposer and won with it. Without fairness it is not, and the kernel proves that the source has no claim. A proposal with a bound that a
start breaks gets no proof.

These run in `..`. Hosted they are the suites `progress_auto`, which measures and passes if it ran, and `progress_auto_controls`.

## Next

- Safety still stops both spanning trees before a rank is looked for. The invariant proposer shares the
  writer's limitations on the domains of choices.
- `cat` lacks a rank and not a smaller region. Every guess fails on a step from a state that is itself a start and not at the goal, and the
  region has to hold each of those: in `cat` every state is a start. No quantity there exceeds 6, so the weight 16 already tried every ordered
  pair of them.
- `ddmin` does not need more time. Its `best` starts as `[0, 1, 2, 3]`, and the certificate writer has cells only for the integers 1 to 8 in a
  sequence, so the start does not fit. The writer asked for ever whether 0 is at least 1, until `landing` in `v11_sym/SymHint.lean` was
  repaired. Now it stops there. A cell for 0 would change existing certificates, so there is none for now.
