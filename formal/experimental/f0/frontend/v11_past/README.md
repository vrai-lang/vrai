# Properties of the past, and deadlines (experimental)

`TemporalStatementV11` calls two shapes of `properties` unsupported. This directory judges them, beside that check and
through its reader, its evaluator and its audit:

- `always(p)`, with `once`, `historically`, `since`, `prev_distinct`, `previously` and `weak_previously` in `p`;
- `within(k) { leads_to(p, q) }`, where `p` and `q` are about one state.

**The published corpus results below use finite replay.** Each proof lists every state that the model reaches, and for
the past every history that reaches it. The kernel checks that list. So a result is about the model with its constants, such as
`within(2)` and `FAST_TRACK = false`, and none is a general proof for other constants or for models of any size.

[The CLI](../cli/README.md) proves the same models by itself, from the source alone, and says `finite` for each. This directory has the
meaning, the checker and its controls.

## Meaning

[`V11Past.lean`](V11Past.lean) has it, and [`PastStatementV11.lean`](../statement_v11/PastStatementV11.lean) is the claim.

- The past of a place is every earlier place of the same behavior, and the place itself. Two behaviors that meet in one state
  keep their own pasts.
- `prev_distinct(p)` asks `p` of the last state that was another one. A step that rebuilds the state makes no previous state.
- `previously(p)` and `weak_previously(p)` ask `p` of the place before, also if a stutter came from there. At the first
  place there is none: `previously` is false there and `weak_previously` is true, and everywhere else they agree. So a
  stutter can change what they say, and never what `prev_distinct` says.
- A deadline counts the steps that change the state. A stutter costs nothing.
- A deadline is about the behaviors that go on (`Program.Progresses`), as in the Rust engine. Waiting forever breaks none.
  A dead end before the goal breaks every one.
- Every predicate must have a value in every reachable state, also where a guard is false.
- `expect` stays an omission in every claim (`expect_retained`). It is evidence for nothing.

Only what `answers` calls unsupported is read again, and only without a constraint, a symmetry and a clause of fairness.
An older outcome is exactly the older claim (`claim_older`).

## Certificates

[`V11PastCert.lean`](V11PastCert.lean) checks them. `V11PastSearch.lean` proposes them and is trusted for nothing.

| Outcome | Certificate |
| --- | --- |
| The past holds | For each state every history that reaches it, with one bit for each part of the formula (`recalls`) |
| A deadline holds | At most how many changes are left at each state, and the bound that this is for (`dues`) |
| Either fails | A lasso and the place where it does (`brokenP`) |

## Experimental induction

`just induction` exercises an alternative proof of the same `SafeP` for fixed constants.
It uses the source and its imports alone. No corpus source, claim, limit or coverage rule changes.
Above its state replay cap, the [experimental CLI](../cli/README.md#symbolic-proofs) can prove a full claim
when all properties are about the past and Spock concurs. The proof form audit remains open
([#837](https://github.com/vrai-lang/vrai/issues/837)).

- [V11PastInduct](V11PastInduct.lean) proves `PastContext.Holds` from an invariant on a state and its history.
  Each atom must answer on every reachable state. The invariant must imply the root bit and survive both
  explicit edges and implicit stutters. `memo_sat` connects that bit to the source formula.
- When the only temporal operators inside `always` are `previously` and `weak_previously` of state predicates,
  [V11PastSym](V11PastSym.lean) uses the two predicate valuations without splitting history bits or comparing states.
  At a start the strong reading is false and the weak reading true. On a move both read the source.
  The check establishes the property with the state as its own predecessor at each start and
  preserves that condition at each destination. Only a source satisfying it needs to pass the step check.
  The theorem `local_next` shows that
  initializing a temporary memo at the source gives the same update as every admissible history.
- For other formulas the checker reconstructs Boolean nodes from history bits and current predicates.
  For `once`, `historically` and `since`, it keeps only results possible for at least one prior bit.
  For example, if `p` holds now, `once(p)` must hold now, even under `weak_previously`. This costs up to two cases per temporal node multiplied together.
  It uses `Past.first` at starts and `Past.next` with the **destination** predicates on a move.
  The theorem `next_independent` lets it skip state equality unless the formula contains
  `prev_distinct`. Even under another operator, `prev_distinct` compares the program states alone.
- At nesting depth `d ≥ 1` of strong or weak previous operators, the invariant also requires the root to
  hold through the next `d` stutters. These expose bits already stored below the root.
  For example, checking `previously(previously(p)) ==> p` one stutter ahead requires
  `previously(p) ==> p` now. Starts must establish the whole invariant and both kinds of step must
  preserve it. This proves the property for arbitrarily many stutters.
- [V11PastBind](V11PastBind.lean) checks the starts with `AroundC` and a symbolic run of `init`.
  It pairs each raw successor with its source. A separate check advances the history on the source alone.
  It takes no start list or reachable-state table. This binding requires no constraints, step properties
  or refinement requests. It preserves the position of an explicit empty step list, including an override
  of an inherited one. It discharges no older temporal requests or deadlines.
- [V11PastPropose](V11PastPropose.lean) tries the root alone, then strengthens an implication by requiring its
  consequent when a Boolean or enum field belongs to a singleton, a pair or their complements. The same
  writer proposes the safety and history certificates. Signed 64-bit bounds for integer cells are proposed
  invariant facts. The kernel checks them at all starts and steps. Failed search leaves the question open.

The positive corpus tests cover `signed_release::reviewed_release`, `shipping_history::signed_orders`,
`history_idioms::clean_native` and `history_idioms::unhold_ship_native`. The other five native past
models have violations. Search must propose nothing for them and each transferred proof must fail separately.
Rejection alone proves no violation. The finite proofs below establish the counterexamples.

The same check covers the five nested and Boolean properties of [`steady`](controls/previous.spock)
and [a switch](controls/induction.spock) with 1,024 initial IDs. The switch asks whether seeing light two
or three positions ago implies having seen it at least once. Two controls fail only after one and
two consecutive stutters respectively. The runner checks theorem dependencies with `auditSym` and
tries rule mutations. It replays five proofs from a switch that copies its ID on one that clears it.
Both updates keep the same predicate values. Only the second can create a distinct predecessor, so
a proof of `historically(!prev_distinct(dark))` must fail to transfer.
It does not classify the proof form or issue a driver verdict.

The CLI group `history_induction` of `just exercise-some` checks the switch with 16,384 initial choices
and checks a counterexample on a single ID. After the first toggle, two stutters leave the light on
for three consecutive positions.

The same group checks [a level](controls/stays.spock) with 16,384 initial choices and no declared
invariant. Each reachable level is at most two. Stuttering at a higher level would break the property
even though every explicit move satisfies it. In two small controls level three is reachable, once
at the start and once after a step. Both refutations must show the stutter at three.

## Finite results

[`V11PastTargets.lean`](V11PastTargets.lean) has 11 models with 14 requests: 5 Full and 6 refuted. All are finite: the largest has
24 states.

| Model | Requests | Claim |
| --- | --- | --- |
| `lease_deadline::two_changes` | `within(2)` | Full |
| `lease_deadline::one_change` | `within(1)` | refuted, `expect` open |
| `signed_release::reviewed_release` | `once` | Full |
| `signed_release::unsigned_release` | `once` | refuted, `expect` open |
| `shipping_history::signed_orders` | `once` | Full |
| `shipping_history::missing_signoff` | `once` | refuted, `expect` open |
| `history_idioms::clean_native` | `once`, `historically`, `since`, `prev_distinct` | Full |
| `history_idioms::unhold_ship_native` | `prev_distinct` | Full |
| `history_idioms::skip_native` | `since` | refuted, `expect` open |
| `history_idioms::revise_ready_native` | `historically` | refuted, `expect` open |
| `history_idioms::ship_held_native` | `prev_distinct` | refuted, `expect` open |

No model of the corpus sets such a property beside one that `TemporalStatementV11` judges.
[`V11PastMixed.lean`](V11PastMixed.lean) proves both kinds in one claim, `.holds ks ps` with neither list empty, for
`kept` of [`mixed.spock`](controls/mixed.spock), and shows that the claim is not Full without the older one.

No model of the corpus has `previously` or `weak_previously` either, so they add nothing to the count above.
[`V11PastPrevious.lean`](V11PastPrevious.lean) proves the models of [`previous.spock`](controls/previous.spock). They have
the same states and differ in one property:

| Property | `previously` | `weak_previously` | `prev_distinct` |
| --- | --- | --- | --- |
| Off ==> the state before is Off | fails at the first state | Full | |
| On ==> the state before is Warm | fails after a stutter in On | fails after a stutter in On | Full |

## Controls

`just controls` breaks one place at a time.

- **Certificates** ([`V11PastControls.lean`](V11PastControls.lean)): the two histories of `unsigned_release` at Queued merged
  into one, a stutter read as a change, a missing state, the certificate of another request, a bound of 2 where the source
  says 1. `merging_is_unsound` shows that a checker which merges histories accepts a property that is false.
- **Sources** (`SOURCES` in [`controls.py`](controls.py)): the bound, a dead end, a cycle, swapped sides, a fault under a
  false guard, a missing or wrong `expect`, each of the three operators for the state before in place of another, and
  forms that must stay open.
- **Reading** (`READINGS` there): a reader that takes one of those operators for another. The theorems of
  `V11PastPrevious` about the text of the source must fail.
- **Rules** (`RULES` there): one change of the meaning or the checker, after which its soundness proof must not compile.

## Running it

`just build`, then `just prove` and `just controls`. On GitHub they are the suites `past` and `past_controls` of
`f0-proofs.yml`. The four-hour run on main includes them, and
`just hosted <branch> "past past_controls"` in [`v11_sym`](../v11_sym/README.md) does so by hand.

## What is missing

- A general proof. No result here holds for every size of a model.
- In the CLI, these properties in a model with handlers, generic functions or imports, or beside a fair refinement that is decided.
- Bounded formulas of branching time, and these properties under a fairness, a constraint or a symmetry. They stay open.
- A comparison with the Rust engine in these suites. The CLI has one: its binary withholds a result that the engine contradicts.
