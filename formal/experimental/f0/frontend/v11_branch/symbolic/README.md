# Branching properties without a state graph (experimental)

[Automatic selection](AUTOMATIC.md) tries the branching checks below from
one source request. It reports each occurrence in order and remains uncounted.

## Fair reachability

For [F0030](../../../../../../docs/F0030-proof-direction.md), this experiment checks a single
`possibly_fair(predicate)`, optionally inside `within(k)`, from a source graph.
The experimental f0 source driver replays this proof in
[FairReachReview](../../cli/FairReachReview.lean) and audits its receipt in
[FairReachConfirm](../../cli/FairReachConfirm.lean). The separate experiment
remains uncounted. The installed controls are in the `fair_reach` group of
`just exercise-some` in the CLI directory.

A [separate experiment on progressing paths](PROGRESS.md) reuses the shape
check for `potentially_always` and failures of `inevitably` without fairness.
[Local witnesses](CHOICES.md) cover independent choices and changing next steps.
[Boundary checks](BOUNDARY.md) handle values written on the last move.
[Bounded paths](ORDERS.md) can also check step properties and declared ranges.

In [fair recovery](../../../../../../spock/specs/fair_recovery.spock), the source
asks two questions the finite reader leaves open. For `fair`, a run can reach
phase 2 in one change, retire to phase 3 and then stutter. For `unfair_parking`,
phase 1 admits only stuttering while acknowledgement remains enabled.
These are instances of the same checker. Neither proof supplies a state, an
invariant or an action by hand.

## What a proof says

[FairReach.lean](FairReach.lean) states the question separately from the checker and search.
Every initial state must have a fair run hitting the predicate. A bound counts changes up to
that hit. The rest of the run can take arbitrarily many steps. In particular, a reachable
goal from which no fair continuation is possible does not witness the property.

* [BranchInduct.lean](BranchInduct.lean) checks a record shape by induction. It checks every
  start and closes the shape under the step using the existing symbolic evaluator.
  An integer field stands for any integer. Case splits follow evaluator questions, such
  as which side of a guard holds. There is no reachable-state list or graph closure.
* [FairReachCert.lean](FairReachCert.lean) requires safety, a value for the goal and
  defined fairness actions throughout the shape. A positive certificate gives a lasso and
  a hit index for each start. The existing temporal checker verifies the steps and weak
  or strong fairness on the loop, including the closing edge. A negative certificate
  requires every goal in the shape to have only stuttering moves and a fairness action
  that can change the state. Raw action enabledness matters even when the model's
  transition cannot take that action.
* [FairReachSearch.lean](FairReachSearch.lean) proposes evidence using only the question.
  It tries simple paths first. If that fails, the same budget allows a second
  search with up to one visit per fairness clause to each state after the hit.
  The first hit still has to meet the deadline.
  A search failure, unsupported symbolic operation or failed induction leaves the
  question open. A build error, timeout or failed audit stops the run with no verdict.

The reader materializes the initial states. The shape works best for flat integer and
Boolean fields. The current step proof leaves bounded state types and invariant slots
open. The reader declines mixed requests, constraints, symmetry, step properties,
refinements and fairness that the temporal reader cannot interpret. The claim is about
one source occurrence at fixed parameters. It gives no meaning to `expect`.

## Checking a request

Use `just build` in [v11_sym](../../v11_sym) for the shared library, then
`just prove` here with the build directory, fresh output directory, Lean,
`surface_ast_dump`, repository-relative source path and model name.
The generated `proof/Result.lean` binds the graph, occurrence and literal verdict.
`proof/Audit.log` records the dependency and axiom check. As in the other f0
experiments, the parser export and the correspondence of these semantics to Rust
remain outside the Lean theorem.

`just controls` takes the same first four arguments and a release Spock binary.
It runs `just proofs` (kernel checks, audits and rejected certificates) and
`just engine` (Spock on the same cases). The [independent example](controls.spock)
adds a queue with 12,000 increments off the short witness path. The engine test
requires more than the default 10,000 states for closure replay, also beyond the
[512-state branching search](../../cli/Select.lean). Only the tests know the
case names and expected outcomes.

The [continuation pairs](../../../../../../ci/language_pairs/last/continuation.spock)
check both forms of `possibly_fair`. At the [junction](junction.spock), the goal
is one change away. A fair loop must cross the same edge twice to take both
exits. Parking at the goal admits a checked refutation. Allowing only the left
exit still violates fairness, but the goal has an outgoing move, so the trap
check leaves that case open.
