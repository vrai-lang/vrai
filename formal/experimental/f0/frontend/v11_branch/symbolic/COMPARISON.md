# Comparing branching answers with Spock

The ordinary CLI stops at the first failing property. In
`recovery_choices::no_rollback` that leaves `can_settle_in_one` unchecked.
Keep that CLI check, including its unchecked list. For a second observation,
[the test oracle](../../../../../../spock/crates/spock_engine/examples/branch_comparison.rs)
lowers the original source once and checks each branching property alone
in its original position in the sequence of runs. All model settings,
fairness, invariants and step obligations stay in force. Each invocation
reports the answers in source order only if every property was checked.
An engine error, another kind of violation, an unchecked property or a
mixed batch stops the comparison.

Use `just comparison-build`, then `just comparison` with the first four
arguments of [the proof recipe](README.md#checking-a-request) and the
resulting `spock/target/release/examples/branch_comparison` executable.
The [comparison](compare.py) runs the automatic proof and its audit
before asking Spock about the same source and model. It checks the entire
[branching cohort](AUTOMATIC.md#branching-cohort) and an independent
five-property batch. Controls include an early failure followed by both
positive and negative answers, a mixed batch, a step violation and an
out-of-range field.

This is an experimental differential test only. The oracle can enumerate
states. Neither its answers nor any part of that enumeration enter the
proof. No source files are rewritten and no coverage is credited.
