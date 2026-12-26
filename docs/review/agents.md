# Agent review rules

Use the [reviewer checklist](review-guide.md) for every review. Read the issue,
affected design and full diff from the merge base. Review independently of the
author. Only a human can [sign off on a headline claim](../../REVIEW.md).

Follow [When to review](review-guide.md#when-to-review).

## What to check

**Extensibility.** Before accepting a refactor or abstraction, ask for a test
that adds a case within its intended scope. Verify that adding the case
requires fewer new obligations than on the base and leaves existing proofs
and code untouched. Wrappers that preserve the old interface do not count
as a new case. Treat line count and diff size as secondary evidence only.

**Proofs.** State the input family, bounds, independent premises and conclusion.
Verify that public statements and their meaning are unchanged unless the
brief calls for a change. Unfold definitions to find circular premises or
fixed inputs hidden behind parameters. Can two distinct inputs use the same
theorem without fresh proof code? Name what it proves and what it still assumes.

Check discriminating controls. For example, a test of ordered list equality
must reject a dropped duplicate even when the set of results stays the same.
Inspect stock Lean output and the axiom audit for each claimed declaration.
Check for `sorry`, new axioms and changes to trusted evaluation.

**Code.** Trace the production entry point through success, refusal and boundary
cases. Check that a regression fails for the intended reason on the base and
passes on the head. A seeded fault can demonstrate failure for a new check.

**CI and gates.** Follow triggers, filters and recipes through to the checks
that can fail the job. Before opening a proof PR, the author verifies that
the Pipeline root or a gate target imports every new `.lean` module, directly
or transitively, and that the build includes each module.
Recheck the import paths and audit list at the reviewed head. A green
`lean-full` run can omit an unreachable module.

**Evidence.** Match inputs, tool versions, artifacts and logs to the reviewed
head. Reconcile counts, skips and failures. Separate what you reproduced from
what the author reported, and Lean guarantees from observed binary behavior.

## Verdict

Use the [verdict format](review-guide.md#verdict) in the review guide.

Give the target SHA, merge base, scope and evidence inspected. For each blocker
include `file:line`, consequence, smallest reproducer, expected result and fix
criteria. Keep suggestions separate.
