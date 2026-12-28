# Progress under fairness (experimental)

A rule that proves `eventually` from a fairness clause, an invariant and a rank, without listing a state. It is applied to
both properties of `spock/specs/coffee_can.spock`, for its models of 100, 1,000 and 3,000 beans.

Each of the three models has a `Full` claim of
[`ProgressStatementV11`](../statement_v11/ProgressStatementV11.lean) here: nothing of the source is omitted.

**This earns no CLI credit yet.** `cli/` does not read the claim, no ledger counts it, and `fairness` and `properties` of
`coffee_can` stay excluded there. See [what is missing](#what-is-missing).

## Checking a request from source

The experimental [fairness driver](auto/fair.py) takes one or more explicit requests.
Run `just fair BUILD OUT LEAN DUMP WRITER PATH.spock::MODEL ...` from this directory.
The build and executable paths are the ones described under [running it](#running-it).
No cohort, hint, saved proof or control model is an input. The driver reads each source graph
once to select a rule. The kernel reads the source settings again to check the selected claim.

| Answer | What passed |
| --- | --- |
| `Full` | The [progress search](auto/README.md) proved the full request under the declared fairness. |
| `Filter.Claim` | The [constrained response checker](auto/FILTERED.md) proved the properties over admitted behaviors, with the original safety scope. The output identifies the filters and any omissions from safety. |
| `ContinuationStatementV11.Checked` | For standalone fairness the kernel proved that every reachable state has defined fair actions and a common fair continuation. The safety omissions are unchanged. |
| `open` | Neither a positive proof nor a refutation is claimed. The output reports why the check stopped. |

Requests for refinement stay open. A constraint selects only the constrained proof. A failure
there cannot lead to a retry with the constraint dropped. All three paths require a start and fair
continuation from every reachable state. Each success needs both kernel checks and the audits.
These results are unsigned and uncounted.

`just fair-controls BUILD OUT LEAN DUMP WRITER` exercises progress and constrained response in a single batch, with
failed requests between successes. The files of [the older proof](#earlier-hand-proof-for-coffee_can)
and the test proposals play no part in `just fair`.

For unconstrained standalone fairness without step properties, [the symbolic proof](StandaloneFair.lean)
uses the shape from safety induction to check every expanded fair action against `next`.
The reader still evaluates initial states. The proof needs no list of reachable states
and makes no termination claim. `just continuation-controls BUILD OUT LEAN DUMP WRITER`
checks the common continuation, the retained omissions and rejection of a borrowed proof.

## The rule

`Progress.lean` is about any `Program` and `Fairness` of `V11Temporal`. `Ranked p f k I Q rank` asks four things of the
states in `I` where `Q` is not true yet:

1. `k` is a clause of the fairness;
2. its action runs through and gives another state (`Enabled`);
3. each step of `next` reaches `Q`, or stays in `I` and does not raise the rank;
4. a step that takes the action of `k` reaches `Q` or lowers the rank.

`Ranked.eventually`: then every fair run that is in `I` at some place reaches `Q` from there on. The clause may be weak or
strong. `Ranked.of_changes` is the case where each step that changes the state lowers the rank.

- Every state may stutter, so a falling rank alone proves nothing. Without a clause the property is false
  (`unfair_refutes`), and where a fair behavior avoids `Q` no clause, invariant and rank exist (`refused`).
- `Enabled` is stronger than `¬ Disabled`. An action that faults is never disabled and never taken, so no behavior is
  fair and a weaker rule would prove everything (`faulty_vacuous`).
- `continues` gives a fair behavior from every state of the invariant, so an answer is not vacuous.

`Holds p f j` is `TemporalContext.Holds` for parts that nothing binds together, and `holds_iff` says they are the same.

## Earlier hand proof for `coffee_can`

The [automatic search](auto/README.md#beyond-the-temporal-search-limit) also proves these three requests.
It reads the source independently of the proof below.

`run.py` first lets `v11_sym/prove.py` prove the invariant and the step properties. `CoffeeCan.lean` adds:

| Fact | Where it is from |
| --- | --- |
| `enabled_above_one`: above one bean `next` is enabled | `State::next` evaluated on any can (`fair_gives`) |
| `Known.falls`: each step that changes the state takes a bean out | `monotonic_decrease`, by `Sym.edge_sound` |
| `Known.parity`: each step keeps the parity of the white beans | `loop_invariant`, by `Sym.edge_sound` |
| `both`: both properties hold | the rule, once for each parity |
| `progress`: they hold of what `readT` gives for the source | `ProgressBind.safeT` |
| `settled`: the `Full` claim | `ProgressStatementV11.claim` |
| `only`: no claim with another scope, property, step property or fairness passes | `claim_fixed` |

## The binding

`ProgressStatementV11.Claim` is `TemporalStatementV11.Claim` with every property proved, and it names the clauses of the
fairness. So it has no meaning of its own, and `claim_temporal` gives the older claim back.

That statement is about `readT`, which runs `init`. `ProgressBind.safeT` does not list what `init` gives. The certificate of
the starts says that `init` runs through, so `readT` gives the program with some starts, and the properties are proved for
whichever they are. The step properties, their own table, the fairness and the properties are all read from the same
graph, and the kernel checks each.

## Controls

`just controls` changes the source of `hundred_beans` in one place at a time.

- **Unfair**: no fairness, fairness of `termination`, fairness of `pick_same_color_black`. The states and the step
  properties still pass. `CoffeeCan.lean` is refused. `Unfair.lean` proves that two white beans may stutter forever, that this is
  fair, that both properties are false of it, and that the rule has no instance.
- **Broken parity**: two white beans give one white bean. The writer refuses the step properties and names
  `loop_invariant`. `Odd.lean` proves that no certificate passes there, and that a fair behavior breaks
  `termination_hypothesis`.

In all four the kernel also proves that the source has no claim of `ProgressStatementV11` under any description, and no
`Full` claim of `TemporalStatementV11` with any outcome (`withheld`).

## The checker for any model

`CoffeeCan.lean` is a proof by hand. `check.py` proves the same kind of claim for a model from a proposal, and lists no state.
The proposal is small, and an automatic proposer has to give nothing else:

    {"measures": [{"property": 0, "part": 0, "region": "State::f", "rank": "State::g", "helper": "State::h"}]}

For a ranked proof there is one measure for each part of a property that comes true later. `region` is a Boolean function of a state, `rank` an
integer one, and `helper` says which clause of the fairness helps there. A number in the place of a name is the same
everywhere. `progresshint` (`ProgressHint.lean`, untrusted) finds the case analysis for it. The kernel then evaluates the
source on states with unknown parts, and checks for any state of the invariant:

| Obligation | What it says |
| --- | --- |
| `answer` | every predicate of the property gives a Boolean |
| `serve` | the action of each clause runs through, and each change that it makes is a step of `next` |
| `entry` | a start, or for leads-to any state where the premise is true, is at the goal or in the region |
| `rest` | in the region and before the goal, the rank is not negative and the helpful action gives another state |
| `near` | each step from there is at the goal, or stays in the region and does not raise the rank |
| `fall` | a step of the helpful clause is at the goal or lowers the rank |

- `ProgressRule.lean`: `Helped.eventually` is the rule of `Ranked` with a clause that may depend on the state.
- `ProgressSchedule.lean`: `serves` gives a fair behavior from every state of the invariant. It takes the first enabled
  clause and moves it to the back of the queue. Whenever a clause is enabled but skipped, it moves closer to the front.
  So a clause that is enabled infinitely often is taken infinitely often, enough for weak and strong fairness.
- `ProgressSym.lean`: what the kernel evaluates, and `holds_of`, by which passing certificates give `Holds`.
- `ProgressProve.lean`: `proved` gives `SafeT` for the source. The claim is that of `ProgressStatementV11`, unchanged.

If the model has step properties, `edges=N` in the options has the safety proof cover them, where N is their place in the model. The
claim then names every one of them, in the order of the source. It cannot leave one out: the claim is a function of the source
(`claim_fixed`), and without the option the kernel refuses the proof, since the source does not pass for one without step properties.

A stutter changes nothing, so it keeps the region and the rank, and fairness is what ends it. The forms with a rule are
the following, and conjunctions of them. Here `p` and `q` have no temporal operator.

- `p`, `always(p)`, `p ==> always(q)` and `always(p ==> always(q))`
- `eventually(q)`, `eventually(always(q))`, `p ==> eventually(q)` and `always(eventually(q))`
- `always(p) ==> eventually(q)`
- `always(p ==> eventually(q))` and `leads_to(p, q)`, each also with `always(q)` in place of `q`

The experimental checker can also discharge an eventuality at entry. In that case `immediate` in the proposal asks
for a proof that the goal holds wherever the duty begins. No fallback region is allowed in this check.

For `always(p) ==> eventually(q)`, the proof seeks a state satisfying `p ==> q`. If `p` holds throughout
the behavior, this witness gives `q`. A single failure of `p` also suffices, even after the start.
In [the shipment control](auto/controls/shipment.spock) a lost tracking label can halt delivery.
Requiring the label only at dispatch makes the promise false.

For `p ==> always(q)`, [ProgressGuard.lean](ProgressGuard.lean) checks a second invariant. Every start must either
falsify `p` or enter that invariant. Every successor must stay in the invariant even if `p` no longer holds. Every
state of the invariant must satisfy `q`. Stuttering preserves the invariant by equality. The proof still requires
the original global safety, totality and fair continuation checks, including on starts where `p` is false.

For `eventually(always(q))`, the proof reaches `q` at entry, by a rank or by intermittent enablement.
[ProgressSym.lean](ProgressSym.lean) also checks `q` before and after every step of `next` from the invariant.
If `q` holds before the step it must hold afterward, even on an action outside the fairness clauses.
Induction from the first witness covers the rest of the behavior, including stutters. This sufficient
condition can miss a goal that becomes false again before settling permanently.

For `always(p ==> always(q))`, every state in the invariant where `p` holds must already satisfy `q`.
For `leads_to(p, always(q))` or its expanded form, the proof may reach `q` later. In both cases
the same preservation check keeps `q` true even after `p` stops holding.

In `just auto-controls`, [a cooling oven](auto/controls/stable.spock) reaches zero under weak fairness.
Adding a restart preserves recurrence but breaks stability. Without fairness the oven can stutter
while hot. The kernel checks a fair counterexample for each failure.

| Proved | States | Claim |
| --- | --- | --- |
| `consensus::live` | 4 | `Full` |
| `binary_search::five_values` | 27,953 | `Full` |
| `holds` of `controls/countdown`, `handoff`, `drain` and `queue` | up to 16 | `Full` |

**The proposals are written by hand. They are test inputs and earn no coverage.** Only a proof whose invariant, region, rank
and clause were found from the requested source alone may count.

`just check-controls` breaks each of the four control models in one place: no fairness (in `handoff` one clause is missing), a
step that raises the rank, a step that leaves the region, and a fair action that is not always enabled. The writer must stop
at that obligation. This alone would only say that it found nothing, so the kernel also checks a fair behavior on which the
property is false, and proves that the source has no claim of `ProgressStatementV11` at all. Then certificates that pass
must not pass for another rank, helper, clause, entry, property or fairness. `queue` is about leads-to.

`stepped` is about step properties. A step that breaks one leaves no claim, although the rank still falls, and the kernel replays that
step from a start. The same steps with only the step property that they keep are proved. No claim passes with a list of step properties
that is not the source's, and the certificate for the one that holds does not pass for the one that is broken.

`just auto-controls` also checks mixed weak and strong fairness from source alone. The clock in
[`mixed.spock`](auto/controls/mixed.spock) must eventually finish, including after every state where it is running.
Spock reports 12,002 states. Fairness for the whole step instead lets the light blink forever. The kernel checks a
counterexample for that change. Removing the tick from `next` while still requiring it to be fair leaves no fair
continuation at the start, so the writer must refuse the proof. These are controls and earn no coverage.

### Intermittent enablement

The experimental automatic search can also prove progress when an opportunity comes and goes.
After trying rank zero it tries each strong clause with each other fair clause in source order.
For such a duty the proposal supplies a `windows` entry with the property, conjunct and two clause indices.
The kernel still checks `answer` and `serve`. [ProgressWindowSym.lean](ProgressWindowSym.lean) checks
the indices against the source, the strength of the first clause and three obligations on the invariant.

| Check | Required before the goal |
| --- | --- |
| `ready` | At least one of the two actions has a path to a different state. |
| `open` | Each change by the second action reaches the goal or enables the first action at one end of the step. |
| `finish` | Each change by the first action reaches the goal. |

If a fair run avoids the goal forever, the first action is never taken. Strong fairness would then disable
it permanently from some point on. That leaves the second action continuously enabled. Even weak fairness
forces it to run, contradicting `open`. [ProgressWindow.lean](ProgressWindow.lean) proves this from any point
on a fair run, which suffices for both `eventually` and `leads_to`.

In `just auto`, `tide_ferry::recurring_windows` now passes in three guesses. Its weak variant
`windows_missed` still has a counterexample. These three-state cases already have finite results.
The default historical cohort in `requests.tsv` is unchanged. `just auto-controls` exercises the same rule
on [a printer reservation](auto/controls/windows.spock) with 12,004 states in Spock. Weakening fairness, keeping the printer busy,
offering only an unchanged state, or allowing the strong action to bypass the reservation each has to
give a checked fair counterexample. Two additional tests substitute the wrong action in the proof of
`ready` or `finish`. The control models earn no coverage.

What it does not do:

- a strong action that needs several intermittent opportunities to reach the goal. The window rule needs
  one change to suffice, and the ranked rule needs the helper enabled until the rank falls or the goal holds;
- constraints and refinements. `proved` takes the last if `SafeR` is proved, but `check.py` has no route for them;
- a rank with several levels, or one that needs the past;
- temporal binders and fairness of an action with arguments. For instance, the existential sender
  in `bcast_folklore::four`'s `reliable_chan` is outside [the statement reader](../v11/V11Temporal.lean).
  The other three properties alone cannot establish the progress claim for that model.

`requests.tsv` records the original classification of the 84 requests for linear-time progress in `cli/corpus.tsv`.

| Standing | Requests | What is missing |
| --- | --- | --- |
| `ready` | 15 | an invariant and a rank. One of them, `bcast_byz::no_bcast`, has no fairness and premises that are never true, so at most 14 can be won by a rank |
| `skeleton` | 3 | a skeleton for a set or a map of integers, in the writer of the safety proof |
| `refinement` | 3 | a route of `check.py` for refinements |
| `reader` | 14 | a reader that accepts the fairness, and for two also formulas that bind variables. Their forms were read by hand |
| `out` | 49 | each has its first reason |

[`auto/`](auto/README.md) looks for the ranks from the source alone and has the measurements.

## Running it

`just build`, then `just prove` and `just controls` for `coffee_can`, and `just check` and `just check-controls` for the checker. They need `surface_ast_dump` and the `symhint` that `just native` of
[`v11_sym`](../v11_sym/README.md) makes. Evidence for a merge needs `RECEIPTS=off`, which reuses no cached proof.

On GitHub they are the suites `progress`, `progress_controls`, `progress_check` and `progress_check_controls` of
`f0-proofs.yml`. The four-hour run on main includes them, and `just hosted <branch> "progress progress_controls"` in `v11_sym` does so by hand.

## What is missing

- The CLI. It needs an entry for the claim in its dispatch, its audit and the review index, and the list of files that
  give the claim its meaning (`p1_progress.json`).
- A search that finds more. [`auto/`](auto/README.md#beyond-the-temporal-search-limit) records the requests above the finite
  search limit, including those that stop before a rank is tried.
- `CoffeeCan.lean` is for up to 3,000 beans, so that no sum overflows, and for the numbers that the loader gives the
  functions of this source today.
