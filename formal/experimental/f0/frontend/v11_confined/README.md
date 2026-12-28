# Temporal properties of models with constraints (experimental)

`TemporalStatementV11` leaves every property of a model with `constraints` or `step_constraints` open. This directory judges them,
beside that check and through its evaluator, its formulas and its audit. A constraint cuts the search and not the model, so what
it means for a property depends on what the property is about. The rules are those of the Rust engine
([`properties.rs`](../../../../../spock/crates/spock_engine/src/properties.rs), `search.rs` and `live.rs`).

**Every result is finite, and none is full without the word constrained.** The proof lists every state within the constraints. The
best result of [the CLI](../cli/README.md) here is `verified-full-constrained`.

## Meaning

[`V11Confined.lean`](V11Confined.lean) has it, and [`ConfinedStatementV11.lean`](../statement_v11/ConfinedStatementV11.lean) is the
claim. A property is split at `&&`, and each part is one of four kinds:

| Part | Asked of |
| --- | --- |
| `p` without a temporal operator | Every start, also an excluded one |
| `always(p)`, `p` about one state | Every start, every state within the constraints, and every successor of one, also an excluded one |
| `always(p)`, `p` with a predicate of a step | Every step from a state within the constraints that changes it, also one that leaves them |
| Everything else, also with an `always(p)` inside | The fair behaviors that begin at an admitted start and take admitted steps, or stutter |

- An action is enabled where it gives another state, also if a constraint excludes that state. It is taken by a step of the behavior,
  so by an admitted one. So if the only fair action leads out, no fair behavior goes on.
- That a property holds needs an admitted start and a fair behavior from every state within the constraints, whatever the
  property is about.
- A failure stands alone: a trace to a start, a state or a step, or a fair behavior within the constraints.
- Every predicate must have a value wherever it is asked, also at an excluded state.

The reader expands finite `all` and `exists` binders over predicates of a single state. Binders over step predicates,
the past, deadlines and branching time stay open. So do models with a symmetry, a fairness clause with a view
(`changes:`) or without an instance, step predicates outside an `always` that is split off, and fair refinement requests.

### One difference to `spock check`

`spock check` asks whether a fair behavior goes on only if a property has a part about behaviors. For `unfair_state` below, whose one
property is `always(known)`, it says `ok`. Here there is no result, as `TemporalStatementV11` has none for a model without
constraints. The difference goes one way: a result is withheld, and none is given that the engine contradicts.

## Certificates

[`V11ConfinedCert.lean`](V11ConfinedCert.lean) checks them, and [`V11ConfinedFast.lean`](V11ConfinedFast.lean) joins them to the tables of
`v11_cert`. `V11ConfinedSearch.lean` proposes them and is trusted for nothing.

| Outcome | Certificate | Theorem |
| --- | --- | --- |
| Holds | A way to a fair loop from every state, plus either a product without a fair run for each live duty or a stability proof for all of them (`provesQ`) | `holdsQ` |
| Fails at a start, a state or a step | The trace, last state first (`brokenQ`) | `violationQ` |
| Fails on a behavior | A lasso (`refutedQ`) | `lassoQ` |

For a liveness formula with an outer `always`, including `leads_to`, the checker can verify the body
starting at every state in the checked table. Every position of an admitted behavior lies in that table.
For example, a response only needs a product starting where its trigger holds and the goal has yet to hold.
The checker still verifies each stutter, admitted successor, fairness condition and continuation. A failing
suffix alone cannot refute a property. A counterexample must start at an admitted initial state.
Above the full-product search limit, the experimental driver tries properties whose live
duties are responses or persistence duties
(`always(A ==> always(B))`). A property must have at least one such duty. Initial, state and
step conjuncts in it still cover excluded starts and raw exits as required above. Only live
duties consume products. In `leads_to(A, B)`, `always(A ==> eventually(B))` and
`always(A ==> always(B))`, each side may combine predicates of the same state with Boolean operators.
The `reply_predicates` and `persistence_predicates` groups in `just exercise-some` cover these forms.
Responses start at unanswered triggers and follow admitted
moves until the reply. Persistence starts at every trigger and follows all admitted moves.
If B fails at the trigger or later, the search declines that proof. Both searches include
stutters and follow the obligation even after A disappears.

All conjuncts and binder instances in one occurrence share the 512 pending states
and 1,250 arcs. Each instance keeps the reader's own bound values.

If that search fails, the driver tries the response quotient from `V11TemporalLinear`
for `leads_to(A, B)`, its expansion `always(A ==> eventually(B))` and recurring visits
`always(eventually(B))`. Here `A` and `B` can be Boolean formulas about a single state.
It groups admitted states by predicate values and progress toward a reply. All instances
share the same limits of 512 classes and 1,250 product arcs. The proposer expands the node
assignment to every concrete member. The kernel checks the emptiness proof against each
admitted step and stutter with its original fairness marks, including raw enablement.

Even a small table can have too many edges. If the ordinary proof exceeds the arc limit,
the driver can keep its fair continuation and try the same quotient for the replies.
The `dense_replies` group in `just exercise-some` covers this case.

A different proof handles occurrences made entirely of `eventually(always(P))`
for state predicates, including a finite family of such duties. On a table
above the product search limit, the proposer assigns each state the longest
distance to a leaf along admitted changes. The continuation proof still checks
a path to a fair loop from every state. The stability proof checks that **every**
admitted change lowers the distance. Thus every behavior eventually stays constant.
At every state that allows fair stuttering, all the predicates must hold, even
if a change is also possible. At other states each predicate must still give a
Boolean answer. A cycle of changing steps defeats this proof and gives no
verdict. `just stability` and the `confined_stability` group of `just exercise-some`
cover the distinction between a valid continuation and a valid rank.

The kernel checks predicate values, product starts and fair continuations on the same slices
as safety. Sampling can help find a fair loop, but every reachable state needs a checked route
to one. The result says nothing about whether a trigger occurs or how long a reply takes.
Open siblings stay open.
The CLI groups `confined_suffixes`, `pending_responses`, `confined_quotient` and `mixed_replies` in
`just exercise-some` exercise these checks.

## Models

[`confined.spock`](controls/confined.spock) has 16 small models, and [`V11ConfinedTargets.lean`](V11ConfinedTargets.lean) what is
proved of each. The first three have the start 0, only the move from 0 to 1, and the constraint `x = 0`:

| Model | Property | Result |
| --- | --- | --- |
| `exits` | `always(x = 0)` | fails: the move leaves the constraint |
| `stutters` | `eventually(x = 1)` | fails: the model stutters at 0 |
| `unfair` | the same, with weak fairness on the move | none: no fair behavior goes on (`unfair_nothing`) |
| `unfair_state` | `always(known)`, with that fairness | none, for the same reason |
| `known`, `circles`, `starts_live` | all three kinds that a state or a behavior owes | hold within the constraints |
| `starts` | `x = 0`, and `always(x < 3)` | both fail at an excluded start |
| `circles_out` | a state and a step outside | both fail |
| `circles_unfair`, `alone` | `eventually(..)` | fail on a stutter. In `alone` the state 1 has no fair behavior, and that does not matter |
| `barred` | three, with a step constraint | one holds, and two fail |
| `undefined`, `empty` | `always(..)` | none: no value at the excluded state, and no admitted start (the engine refuses that one) |
| `unsupported` | a predicate of a step inside `eventually` | stays open beside one that holds |
| `free` | no constraint | left to the older statement |

## Controls

- [`V11ConfinedControls.lean`](V11ConfinedControls.lean): traces, lassos, proofs and claims with one thing changed, which the kernel
  refuses. `never_exits` and `never_stutters` say that no proof passes where the property fails.
- `RULES` in [`controls.py`](controls.py): each rule above broken in one place, in the meaning or in the checker. The modules and the
  theorems about the models are compiled again, and the first declaration that fails must be the one that the rule is there for.
- The groups `confined`, `confined_receipts` and `confined_boundary` of [`exercise.py`](../cli/exercise.py): the same models from the
  binary, changed receipts, and changed evidence between the phases.

## The corpus

These were the results for 13 corpus models before the reader expanded finite binders and the driver
checked pending responses. See [Certificates](#certificates) for what the checker supports today.

| Models | Original result |
| --- | --- |
| `replicated_log`: `stuttering`, `insufficiently_fair_a`, `_b`, `_c` | refuted, by a fair behavior within the constraints |
| `replicated_log`: `mc`, `exec_fair`, `effectively_false_a`, `_b` | open: a binder in the formula |
| `alternating_bit::two_data`, `tcp::two_peers` | open: a binder in the formula |
| `ewd998`: `small_live`, `four`, `five` | nothing here: too many states to list. [`RankingStatementV11`](../statement_v11/RankingStatementV11.lean) has the claim about their property, by induction |

## Running it

`just build`, then `just prove` and `just controls`. On GitHub they are the suites `confined` and `confined_controls` of
`f0-proofs.yml`, and `just hosted <branch> "confined confined_controls"` in [`v11_sym`](../v11_sym/README.md) runs them.
