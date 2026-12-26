# Experimental quantified response under constraints

This draft extends the [conditional recurrence experiment](../v11_recurrence).
It checks a different property shape, with the same source binding, safety
closure and checked fair continuations. No CLI claim or count changes.
The intended consumer is the experimental source driver's constrained
path after review of the statement and approval of new evidence.

## What is checked

The reader recognizes conjunctions of `all` with a `leads_to` body.
Each argument is an inline predicate of one state. Both predicates use
the same tuple of values from a nonempty expansion of the binder domains.
The theorem requires every instance, in source order. Conjunctions that
contain any other form stay open as a whole.

On each fair run, a trigger requires a goal at the same time or later.
The [certificate](V11ResponseCert.lean) assigns numbers to a set of
states where a reply may still be owed. The kernel checks that

- every trigger without a simultaneous reply is numbered,
- every admitted move from a numbered state without a reply either
  reaches a reply or stays numbered, even if the trigger has disappeared,
- every move that keeps a reply pending, including a stutter, satisfies
  the existing emptiness check for the fairness conditions.

A run that never replies would therefore have an infinite fair suffix
inside that set. The emptiness theorem rules this out. Fairness uses raw
enabledness and actual admitted pairs. As with recurrence, the theorem
also requires a fair extension from every reachable state. Other property
occurrences, pending refinements and trigger reachability are outside it.

## Running the experiment

Use the f0 `cache-build` recipe with layer `cli`. In this directory
`just prove BUILD LEAN DUMP ENTRY MODEL...` uses absolute paths to
the build, Lean, `surface_ast_dump` and the requested source.
The proposer only searches the pending part of each instance for
cycles, summing the vertex and arc counts across instances against
`Select.searchable` and `Select.arcs`. A fair pending cycle, missing
evidence, a fault or a budget failure cannot produce a proof.

`just controls BUILD LEAN DUMP SPOCK` compares with ordinary Spock.
It distinguishes weak and strong fairness for an intermittently enabled
action, keeps a request pending when the trigger stops holding, checks
the last instance of a conjunction and requires machine closure.
It also tests forged evidence directly and exercises independent starts
beyond the sample. At states with every raw clause disabled, stuttering
itself gives a local fair continuation. The kernel checks such a loop
before any predecessor can use it.
