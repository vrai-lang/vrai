# G4 M3 plan · one quantified update through production

Use the unchanged [publish fixture](../../formal/experimental/f0029/fixtures/publish.spock)
and its `workers` model. One choice, `any w: Worker { self.publish(w) }`,
covers the entire `next` action. It exercises a guard, a map write and
set insertion. Republishing an already recorded worker supplies a
successor even when everyone has published.

## Proof target

For every positive N, including the two-worker anchor, start from the
actual `checkModelInfo` result proved by
[M2](../../formal/experimental/f0029/FamilyChecked.lean). Prove the
following in sequence, without assuming translation success.

1. Recover the state layout and selected `next` through
   [`Tr.stateOf` and `Tr.behaviorOf`](../../formal/Pipeline/Pipeline/Surface/Tr/Model.lean).
   Extend M2's recording evidence to the body lookups the translator
   consumes, including binder types, expression types and call resolution.
   Check the specialization-specific lookups before using fallback entries.
2. Prove `Tr.stepActOf` produces a typed action through the production
   choice, inlining, guard and record-update rules. Keep the binder and
   update lemmas independent of fixture names.
3. For every represented input record, compare evaluation of that action
   with [`Source.successors`](../../formal/experimental/f0029/ModelMeaning.lean).
   Require equal ordered successor lists, including duplicates, and equal
   fault flags. Check both enabled and blocked actors. A false guard yields
   no successor and no fault. Reuse the every-N table read and write proofs.

## Evidence and decision

Redirect the recorded call to a missing method and require translation
to fail. At N = 2, redirect one worker's map write to the other worker
and exhibit a different successor from the all-waiting state. Use the
existing stalled mutant to distinguish republishing from deadlock on
an all-published record.

Measure each stage separately in the family gate using the lane wrapper.
Report checkpoints, reusable rules, wall time, peak memory and axioms.
Separate shared builds from per-export costs and compare the installed
record test against the M2 baseline. Revisit the
[52–104 checkpoint translation estimate](f0029-family-agreement.md#remaining-g4-estimate)
after independent review. Stop on a semantic mismatch or a need for
whole-pass reduction.

This pilot leaves initialization, generated type checks, full model
agreement and [SI-05](https://github.com/vrai-lang/vrai/issues/551) open.
The production checker stays authoritative. No signed claim changes.
