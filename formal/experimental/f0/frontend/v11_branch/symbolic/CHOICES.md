# Local branching witnesses (experimental)

[LocalChoices.lean](LocalChoices.lean) checks a formula at a symbolic state.
A conjunction can choose a different successor for each side. `possibly_next`
requires a changing edge. `possibly` can also use the current state. For
`within(k)` the current state costs zero and a changing edge costs one.
The search here tries at most one move per existential. A longer path,
a failed split or an unsupported formula can leave the whole batch open.

[ChoiceCheck.lean](ChoiceCheck.lean) checks a top-level `always_branch`
or its bounded version on a closed shape covering all reached states.
Other formulas start at each initial state. Independent checks cover
diagnostics and total evaluation of *every* atom, even one that a Boolean
shortcut would bypass. The result uses the existing `SafeW` statement with
all selected source occurrences. The experiment requires a nonempty batch
and rejects a mismatch with the number of source properties.

The intended consumer is the experimental f0 source driver. Use `just choices`
with the [same arguments as `just prove`](README.md#checking-a-request).
`just choice-proofs` takes the first four arguments. It checks the proof
roots and exercises failed obligations, including dropping one property.
`just choice-engine` takes a release Spock binary. The [test model](choices.spock)
puts a long chain before either exit. Only the controls refer to case names.

The source export and comparison with Spock remain outside Lean. There is
no driver or coverage change. These results remain uncounted.

## When a choice is impossible

[Exclusion.lean](Exclusion.lean) checks a sufficient reason that an exit can
never be reached. At one initial state its predicate is false. On the symbolic
shape, every edge from a state where the predicate is false preserves that
fact. This permits the shape to include the exit itself. Checking only the edges
of the initial state would wrongly refute an exit that takes two steps.

A zero deadline needs only the current value. For `possibly_next` the checker
inspects every changing edge from the selected start. A top-level universal
can be refuted at time zero, including under any bound. Other failures of the
positive search remain inconclusive.

[ExclusionCheck.lean](ExclusionCheck.lean) requires a verdict for each
occurrence and at least one refutation. The proof supplies a separate
`SafeW` or `ViolationW` for each. This matters for
[recovery choices](../../../../../../spock/specs/recovery_choices.spock),
where settlement in one step stays possible after rollback is disabled.
Spock reports a model-level failure. Only the Lean result here reports
the additional positive answer on that failing model.

Use `just exclusion`, `just exclusion-proofs` and `just exclusion-engine`
with the same arguments as their experimental counterparts above. The
[controls](exclusion.spock) change the transition, deadline, possible starts
and disjunction while leaving the checking policy fixed.
