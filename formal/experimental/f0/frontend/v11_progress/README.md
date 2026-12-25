# Progress under fairness (experimental)

A rule that proves `eventually` from a fairness clause, an invariant and a rank, without listing a state. It is applied to
both properties of `spock/specs/coffee_can.spock`, for its models of 100, 1,000 and 3,000 beans.

**This earns no CLI credit.** `cli/` does not use it, no ledger counts it, and `fairness` and `properties` of
`coffee_can` stay excluded there. See [what is missing](#what-is-missing).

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

## `coffee_can`

`run.py` first lets `v11_sym/prove.py` prove the invariant and the step properties. `CoffeeCan.lean` adds:

| Fact | Where it is from |
| --- | --- |
| `enabled_above_one`: above one bean `next` is enabled | `State::next` evaluated on any can (`fair_gives`) |
| `Known.falls`: each step that changes the state takes a bean out | `monotonic_decrease`, by `Sym.edge_sound` |
| `Known.parity`: each step keeps the parity of the white beans | `loop_invariant`, by `Sym.edge_sound` |
| `progress`: both properties hold | the rule, once for each parity |

`progress` is about the program that `readC` gives (`BoundC`), and the fairness and properties that `answers` gives
(`asks`). The kernel checks both against the exported graph.

## Controls

`just controls` changes the source of `hundred_beans` in one place at a time.

- **Unfair**: no fairness, fairness of `termination`, fairness of `pick_same_color_black`. The states and the step
  properties still pass. `CoffeeCan.lean` is refused. `Unfair.lean` proves that two white beans may stutter forever, that this is
  fair, that both properties are false of it, and that the rule has no instance.
- **Broken parity**: two white beans give one white bean. The writer refuses the step properties and names
  `loop_invariant`. `Odd.lean` proves that no certificate passes there, and that a fair behavior breaks
  `termination_hypothesis`.

## Running it

`just build`, then `just prove` and `just controls`. They need `surface_ast_dump` and the `symhint` that `just native` of
[`v11_sym`](../v11_sym/README.md) makes. Evidence for a merge needs `RECEIPTS=off`, which reuses no cached proof.

On GitHub they are the suites `progress` and `progress_controls` of `f0-proofs.yml`. Each push to main that changes the
proofs runs them, and `just hosted <branch> "progress progress_controls"` in `v11_sym` does so by hand.

## What is missing

- A statement. `readT` binds the fairness and the properties to the source, but it takes the finite route, which lists the
  states. A claim needs that binding for the symbolic route, and an entry in the audit of the CLI.
- A search. The rank and the invariant are written by hand for `coffee_can`. The ranking driver should propose them.
- A second model. Only `coffee_can` has used the rule.
- `CoffeeCan.lean` is for up to 3,000 beans, so that no sum overflows, and for the numbers that the loader gives the
  functions of this source today.
