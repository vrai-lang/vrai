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
