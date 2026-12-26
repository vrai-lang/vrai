# Experimental direct response under constraints

This alternative proof of [quantified response](../v11_response) uses
the same reader and statement. It is a candidate for the experimental
source driver and remains uncounted pending approval.

For each binder instance, look for one fixed fairness clause. Wherever
the goal is false, its action must be enabled and every raw changing
outcome must establish the goal. If a reply never arrives, that clause
is continuously enabled on the waiting suffix. Weak or strong fairness
then requires the action to occur, which gives a contradiction.

It matters that the clause is fixed. Alternating between two actions
that are enabled in turn can keep both weak fairness promises while
never answering. It also matters that every changing outcome answers.
One good outcome of a nondeterministic action cannot force the reply.

A separate check proves that every reachable state admits a fair
continuation. A raw action whose only result crosses a constraint can
be enabled, but the continuation cannot take that step. Replay checks
source binding, all binder instances, safety, predicate and action
definedness, the clause indexes and the continuation witnesses.
The sliced safety replay reuses the raw successors for each proposed
step toward a fair loop. It must find the target among those successors,
check its admission from this state and check a strictly smaller
distance to a loop. No product graph of waiting states is required.
The process and proof budgets are unchanged.

Use the f0 `cache-build` recipe with layer `cli` and this directory's
`just prove BUILD LEAN DUMP ENTRY MODEL...` with absolute paths to
the build, Lean, `surface_ast_dump` and the requested source file.
The `just controls BUILD LEAN DUMP SPOCK` recipe compares the proof with
ordinary checking, including alternating weak clauses, a nondeterministic
action with a bad outcome and a blocked reply.
