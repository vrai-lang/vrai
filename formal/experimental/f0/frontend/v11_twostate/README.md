# Binders and predicates of a step in temporal properties

Experimental. The CLI does not know this directory, and no claim of it is signed.

`TemporalStatementV11` calls two forms of `properties` unsupported that `V11Two` reads: `all` and `exists` over a finite
domain, and a predicate of a step, written in place or as a path to a function of two states. The first target is
`spock/specs/hour_clock.spock::live`, unchanged.

| file | role |
| --- | --- |
| `V11Two.lean` | reader and meaning |
| `../statement_v11/TwoStatementV11.lean` | the claim: the older claim, with the list of the properties that are read here |
| `V11TwoCert.lean` | checker of lassos and of products of states with a formula |
| `V11TwoSearch.lean` | untrusted search |
| `V11TwoTargets.lean` | the claim about the hour clock |
| `V11TwoControls.lean`, `controls/steps.spock` | controls |
| `run.py` | `just prove`, and `just sweep` for the corpus |
| `engine.py` | `just engine`: verdicts and lassos against the Rust engine, on the controls and on 600 generated formulas |

A predicate of a step is judged on the pair of a state and the next one. On a step that changes nothing, as in the Rust
engine, it holds under `always` and not under `eventually` or `leads_to`, and each `!` and each left of `==>` between that
operator and the predicate turns this around. A property is proved conjunct by
conjunct, each with its own product, so twelve hours are twelve products and no one product of all of them.

The controls:

- a clock that skips from 5 to 7 fails `all_times`, and the proof of the real clock does not pass for it;
- a proof without its arcs from a state to itself is refused, and so is one from a search that leaves stutters out;
- eleven of the twelve hour proofs are not enough, nor is one of them twice;
- `steps.spock` has what a stutter satisfies under each operator and under a negation, and four forms that stay open.

## Omissions

- A model with constraints or a symmetry, or with a fairness that `V11Temporal` has no meaning for, has nothing judged
  here.
- `!`, `&&`, `||` and `==>` over a predicate of a step with no temporal operator between stay open: the engine makes one
  predicate of the whole. A predicate of a step outside every temporal operator is refused.
- A binder over no value, or over a domain that faults, stays open. So does the past, a deadline and branching time.
- Only conjuncts at the root are split. A conjunction under a temporal operator, or `exists` over a large domain, has one
  product with two guesses for each temporal operator at each state. The search tries at most 12 operators in one
  conjunct, and leaves the property open beyond that. An exhausted budget is no verdict.
- `TwoStatementV11` is not in `review_v11/index.json`, and neither the CLI nor `f0-proofs` runs this directory.
