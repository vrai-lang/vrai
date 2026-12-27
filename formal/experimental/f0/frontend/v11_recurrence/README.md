# Experimental conditional recurrence under constraints

The experimental source driver can replay this unsigned F0030 statement
for one occurrence. It makes no change to the ledger. The standalone
recipes below exercise the underlying rule independently.

## What a proof says

For a constrained model, the source reader recognizes

```text
(all binders { eventually(always(step)) }) ==> always(eventually(goal))
```

Here `step` is a two-argument closure that tests `steps_to(s.action(args), t)`,
optionally preceded by `t == s ||` or `s == t ||`. Arguments are names
from the quantifier. The finite expansion gives each instance its own
cutoff. The goal is one state predicate. The reader rejects an empty
family and keeps the confined reader's refusals for symmetry, views and
vacant fairness clauses.

[`Claim`](V11Recurrence.lean) binds the graph, model, scope and property
position to that reading. It requires safety, an admitted start, defined
predicates, a fair continuation from every reachable state and the
implication on all fair behaviors. It makes no assertion about other
property occurrences or whether any fair run satisfies the antecedent.

[`recurrent`](V11RecurrenceCert.lean) takes the maximum of the finitely
many cutoffs. At every non-goal state, the intersection of the guards'
raw changing successors must be empty and some raw fairness action must
be enabled. Hence a non-goal state on that suffix could only stutter
forever, contradicting weak or strong fairness. A failed local test
leaves the property open.

A separate check follows a decreasing distance to a fair loop. The
engine's constraints admit starts and changing pairs. Stutters remain
legal. A fair action can be enabled by an excluded successor, but only
a taken pair of the actual behavior counts. The ordinary safety checks
still inspect raw successors before filtering.

## Replaying a request

Use the f0 `cache-build` recipe with layer `cli`. In this directory
`just prove BUILD LEAN DUMP ENTRY MODEL...` takes the build directory,
Lean executable, `surface_ast_dump`, source file and model names.
Use absolute paths. `just controls BUILD LEAN DUMP SPOCK` compares
positive, false and non-machine-closed examples with the ordinary
Spock binary and checks rejected evidence in Lean.

The untrusted proposer enumerates a safety closure up to
`Select.replayable`. Only a subgraph bounded by `Select.searchable` and
`Select.arcs` is searched for fair loops. Backward propagation assigns
distances over the safety closure. Before sampling, the proposer also
checks whether staying at a state is already fair because every raw
clause is disabled. There is no property product.
Replay reuses `cli/check.py` process limits, checks the table in slices
and runs `auditRoot` on the final theorem. The parser/exporter supplies
the graph. The kernel checks the reading of that graph and all evidence.
Only `kernel checked` reports a successful replay. An open result never
certifies a violation.

## Evidence about the premise

The driver returns the implication together with its condition and the
property position and index in both the result and its receipt. Each
assignment has its own cutoff. Choosing a different assignment on each
step does not suffice.

* `unknown` is the default. A failed witness search says nothing about
  whether the premise can hold. In particular, the stationary witness
  requires an explicit stutter disjunct.
* `witnessed` checks an admitted start, optionally one admitted step,
  and a constant fair suffix with every raw fairness clause disabled.
* `impossible` checks disjoint changes and some enabled raw clause at
  **every** reachable admitted state, including goals. Any common tail
  would have to stutter forever, violating fairness.

Even the last case proves the source implication. None asserts
unconditional convergence, unconstrained liveness or a nonvacuity pass.
The driver leaves sibling properties open and keeps the corresponding
omissions. See the CLI exercise group `conditional_recurrence`.
