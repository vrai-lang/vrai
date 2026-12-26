# Values that change at the last move (experimental)

A log can stay empty until a final action records an outcome. Requiring
that action to preserve an empty log would lose the witness. Accepting
every state with an arbitrary log can make later predicates impossible
to check. [Boundary.lean](Boundary.lean) checks another sufficient condition.

The checker proposes two record shapes from the first start. It keeps
unknown field domains at their initial values and lets Booleans and
nullary variants vary. Integers are symbolic in the first proposal and
fixed at their initial values in the second. Every start must fit the same
successful shape. Every symbolic successor must either fit or pass the
following checks.

* The transition runs without fault and meets the normal deadlock rule.
* Every requested atom evaluates, including predicates off the witness.
* Every outgoing edge preserves the entire state. A terminal predicate
  alone cannot discharge this obligation.

The resulting invariant is the shape together with checked states that
can never change. This gives safety and total predicates for the existing
[local witness check](CHOICES.md). The theorem binds the resulting
`SafeW` to the source graph. The parser export and Spock comparison
remain outside Lean. The experiment checks declared ranges and declines
invariant slots, step properties, refinements and constraints.

Use `just boundary` with the [arguments of `just prove`](README.md#checking-a-request).
`just boundary-proofs` takes the first four arguments and `just boundary-engine`
takes a release Spock binary. The [controls](boundary.spock) exercise both
empty successor lists and self-loops, a missing exit, a fault and an
outgoing change despite a terminal predicate. This is intended for the
experimental f0 source driver and has no coverage credit.
