# Questions about chances (experimental)

`almost_surely`, `positively_all` and `positively_exists` over `eventually(P)`, for models with `random` in `next`. The older
statements call them unsupported. This directory judges them beside those checks and through their reader, evaluator and audit.

**The results are finite proofs over enumerated states**, and each is for **all** positive weights, since the source gives none.
The CLI does not dispatch to this directory yet, so no result here counts as automatic coverage.

## Meaning

[`V11Chance.lean`](V11Chance.lean) has it for any list of choices, [`V11Prob.lean`](V11Prob.lean) applies it to a model, and
[`ProbStatementV11.lean`](../statement_v11/ProbStatementV11.lean) is the claim.

| Question | At a start |
| --- | --- |
| `almost_surely(eventually(P))` | For every scheduler and every `m ≥ 1`, some `n` makes the chance to miss `P` through step `n` less than `1/m` |
| `positively_all(eventually(P))` | For every scheduler, some `n` makes that chance less than 1 |
| `positively_exists(eventually(P))` | The same for some scheduler |

- Each arm of `next` is one choice of the scheduler. `random x in S { .. }` gives that choice an outcome for each element of `S`. An
  arm without a draw has one outcome, and an arm that gives no state, also a draw from an empty set, is no choice.
- A scheduler sees every state so far. It may take a choice that changes nothing forever.
- Weights are positive, sum to one for each choice, and stay the same whenever that choice is taken at that state. They are
  numbers of any ordered field without infinite elements, so the claim covers irrational ones without a construction of the reals.
- Without a choice the state stays as it is. A goal that is true at the start counts as reached.
- A property holds if it does at **every** initial state. It fails if some start has the answer no for all weights, which is
  more than that it does not hold. `Question.apart` proves that no question has both answers.
- The goal must have a value in every reachable state, also for a refutation.
- `expect` stays an omission in every claim (`expect_retained`). It is evidence for nothing.

The limit is the definition of probability one here (F0030). That it equals the measure of the runs that reach `P` is a theorem for a
separate package, and is not proved.

**What the set of steps forgets.** A coin that may miss, and a coin beside a scheduler that may wait, can have the same steps. So the
arms are run one by one, and `Program.choices_edges` proves that their outcomes together are exactly the steps that every
other check is about. `same_steps` in [`V11ProbTargets.lean`](V11ProbTargets.lean) shows the two models of `retry_delivery.spock`
with equal steps and different answers.

## What is read

As in the Rust validation: every property of the model is one of the three questions, or none is judged. Each arm of `next` has
only `let` and `require` before its one state or its one draw, and some arm draws. `init` draws nothing. There is no constraint, symmetry or clause of
fairness. Anything else keeps the answer that it had.

## Certificates

[`V11ProbCert.lean`](V11ProbCert.lean) checks them, by the theorems of [`V11ChanceCert.lean`](V11ChanceCert.lean).
`V11ProbSearch.lean` proposes them and is trusted for nothing. A certificate gives some states a number, and whether a state
has one decides the question there, both ways:

| Numbers | A state with one | A state without one |
| --- | --- | --- |
| `draws` | has the goal, or a choice, and each choice has an outcome with a smaller number | has no goal, and no choice or one whose outcomes all have no number |
| `leads` | is a target, or may go on and some outcome of some choice has a smaller number | is no target, and does not go on or no outcome has a number |

`positively_all` is yes where `draws` has a number, and `positively_exists` where `leads` to the goal has one. `almost_surely` is no
where a way that has not seen the goal leads to a state without a number in `draws`.

## Results

| Model | Question | Claim |
| --- | --- | --- |
| `retry_delivery::fair_coin` | `almost_surely` | Full |
| `retry_delivery::scheduler_can_refuse` | `almost_surely` | refuted, `expect` open |
| `retrying_delivery::retry` | `almost_surely`, `positively_all` | Full |
| `retrying_delivery::may_park` | `positively_exists` | holds, `properties` and `expect` open |
| | `positively_all` | refuted, `properties` and `expect` open |
| `retrying_delivery::may_lose` | `positively_all` | holds, `properties` and `expect` open |
| | `almost_surely` | refuted, `properties` and `expect` open |

One outcome is about properties that hold or about one that fails, as in the older statements. So the last two models have two
claims each, and each claim leaves the other question open.

**The [CLI](../cli/README.md) decides 6 of the 8 from the source alone.** It makes one claim for a model, and one that fails goes
first. So the `positively_exists` of `may_park` and the `positively_all` of `may_lose` stay open there. Only the theorems written
out here prove those two.

The reader, the search, the checker and the statement know no model. The theorems in `V11ProbTargets.lean` and
`V11ProbControls.lean` are written out for each model, and the CLI uses none of them.

## Controls

- **Models** ([`V11ProbControls.lean`](V11ProbControls.lean)): 14 in [`chances.spock`](controls/chances.spock), each for one thing that decides an answer (two arms
  in place of one draw, a trap, a trap behind the goal, a draw from nothing, a second start). 10 in
  [`refused.spock`](controls/refused.spock), which the engine refuses. Here nine stay open and the one with a `view` is refused.
- **Certificates** (there too): a missing number, numbers that do not go down, the numbers of another question, a way past
  the goal, a missing state, a start that is none.
- **Sources, reading and rules** ([`controls.py`](controls.py)): one place changed each time, with another verdict, a theorem
  that must fail, or a soundness proof that must not compile.

## Running it

`just build`, then `just prove` and `just controls`. `just engine` asks the Rust engine about the same models.

## What is missing

- A claim of the CLI about the questions that hold beside one that fails ([#822](https://github.com/vrai-lang/vrai/issues/822)).
- The bridge from the limit to the probability of `eventually(P)` in Mathlib.
- A general proof. No result here holds for every size of a model.
