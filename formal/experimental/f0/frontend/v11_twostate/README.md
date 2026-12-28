# Binders and predicates of a step in temporal properties

Experimental and unsigned. The command can [review omitted properties](../cli/README.md#experimental-review-of-omitted-properties)
without changing its receipt.

`TemporalStatementV11` calls two forms of `properties` unsupported that `V11Two` reads: `all` and `exists` over a finite
domain, and a predicate of a step, written in place or as a path to a function of two states. The first target is
`spock/specs/hour_clock.spock::live`, unchanged.

| file | role |
| --- | --- |
| `V11Two.lean` | reader and meaning |
| `V11TwoFamily.lean` | additional reader for families of fair actions |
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

## Replay one source request

`just request` takes the same build directory, fresh output directory, Lean and exporter as `just prove`,
then a source path from the repository root and a model name. For ordinary fairness it writes a theorem in
`request/Request.lean` under the existing unsigned `TwoStatementV11.Claim` and audits that root.
The Rust parser and graph export remain outside the theorem. This runs separately from the installed
checker, with no installed receipt or coverage credit.

The search starts with occurrences unsupported by the older temporal reader. When a two-state proof
is available, the request also checks the properties that reader selected, on the same states and
with the same fairness. Each reader checks its own evidence. A failure needs one checked lasso.
Otherwise every selected success needs all its conjuncts and the source safety checks.
The output gives the decided setting positions and indices, omitted settings and open property occurrences.
Even a proved property leaves its setting omitted if another occurrence there is open. A search with
no decision, failed replay, failed audit or exhausted budget gives no verdict.

When the ordinary reader leaves fairness unread and selects no step predicate, the request tries
`readFamilyTwo`. It uses the expanded context only if that reader selects a property. Each
`family holds` or `family refuted` line identifies an individual property. Its audited theorem is
in `request/Check<position>_<index>.lean`. State-only siblings use the same fairness and their
own temporal certificates. The `open` line lists remaining property positions. Even an empty
list here gives no safety or whole-model claim.

`just family-requests` compares strong, weak and missing fair actions on a clock with both state
and step binders. It also keeps views and vacant clauses open and checks that the language pilot's
`moving` and `missing` models and the original hour clock still use the ordinary route.

`just request-controls` takes the same arguments as `just engine`. It compares the temporal step pair,
mixed lists, a stuttering run, a cycle with one bad closing edge and the original hour clock with Rust.
In [the mixed controls](controls/request_edges.spock), both properties of `sibling` hold, a stutter
refutes `visits` in `missed`, and `branching` retains an open occurrence. The controls also test
missing self arcs and exchanging occurrences or sources.

## Omissions

- Both readers leave constraints and symmetry open. The original reader also leaves fairness outside
  `V11Temporal` open. The additional reader below covers some of those models.
- `!`, `&&`, `||` and `==>` over a predicate of a step with no temporal operator between stay open: the engine makes one
  predicate of the whole. A predicate of a step outside every temporal operator is refused.
- A binder over no value, or over a domain that faults, stays open. So does the past, a deadline and branching time.
- Only conjuncts at the root are split. A conjunction under a temporal operator, or `exists` over a large domain, has one
  product with two guesses for each temporal operator at each state. The search tries at most 12 operators in one
  conjunct, and leaves the property open beyond that. An exhausted budget is no verdict.
- `TwoStatementV11` is not registered for a receipt in `review_v11/index.json`.

## Quantified properties under family fairness

The separate experimental reader in [V11TwoFamily](V11TwoFamily.lean) combines
two expansions. For example, in a question asking whether every participant
gets served, **each participant's question uses all the fair actions**. Pairing
only the actions and questions with matching indices would change the behaviors.

`readFamilyTwo_reads` relates each additional question to an unsupported entry of
the behavior reader and identifies the temporal context with the projection of
`readB`. The fairness comes from the same source as the formula. The reader
requires a nonempty family, no vacant clauses, and no views. A view would require
checking its definedness even outside a failing lasso. Constraints and symmetry
still leave these properties open.

* `just families` compares the [clock controls](controls/families.spock) with
  Spock in both directions and checks [the proofs](V11TwoFamilyControls.lean).
  The cycle that repeatedly skips hour 3 is weakly fair. Strong fairness excludes
  it. Dropping the final instance permits a stutter at 3.
* `just family-sweep` uses the existing sweep's search and kernel budgets.
  For each proposed proof or lasso it generates a theorem about that source,
  model and property and runs the existing root audit. An inconclusive row
  carries no verdict.

For a positive result the kernel checks the starts, closure, definedness and
fair continuations, then each conjunct in its own reduction within the same
module. `TwoContext.parts_step` checks the head against the next proof, and
requires the whole remaining suffix to pass too. `provesTwo_of_parts` recovers
the original check. Splitting cannot hide a missing proof. A refutation needs
one fair lasso that violates the requested formula.

The input of each theorem is the exported source graph. The Rust parser and
graph export still sit outside the theorem. Only the synthetic controls have
handwritten fixtures. The sweep uses no model names to select proof rules.

In a local sweep of 95 models with properties, this reader picked up 22
requests on 12 models. The kernel checked and the root audit accepted
`dining_philosophers::five` (`no_starvation`) and
`dining_philosophers_pcal::five` (`nobody_starves`). Spock also accepted both
models with no unchecked properties. The other 20 requests exceeded the
300-state exploration budget. The unrelated `coffee_can::three_thousand_beans`
search timed out before selection.

These are individual property results. Even when checked through the experimental
command they leave the receipt, form audit and counts unchanged.
