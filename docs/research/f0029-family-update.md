# G4 M3 · one quantified update through production

For every positive carrier size, production translation succeeds on the
entire `next` of [publish](../../formal/experimental/f0029/fixtures/publish.spock),
model `workers`. Evaluating the result gives exactly the experimental
source's **ordered list of successors and fault flag** for every input
value. This includes duplicate successors, invariant violations and
malformed tables. No invariant, checker success or translation success
is a hypothesis.

[FamilyAgreement](../../formal/experimental/f0029/FamilyAgreement.lean)
proves this as `productionAgreement`. Its witnesses connect
`Check.checkModelInfo` on the size-specific graph, `Tr.stateOf`,
`Tr.behaviorOf`, `Tr.stepActOf` on the selected behavior and
`evalActionM` under `Surface.elabCfg`. The right side is
`(instanceAtSize n pos).source.successors v`.
`anchorAgreement` specializes to the original exported graph and compares
directly with `checked.source.successors` at two workers.

The experimental driver's family path is the intended consumer.
`experimental-family-passes` checks the proof against surface exports.
The installed driver and signed claims are unchanged. The production
checker remains authoritative. This covers the step entry point only.
The [M4 production proof](f0029-family-publish.md) extends it through
`Tr.trModel` and `Frontend.tr` to `ElabSafe` for publish.

## Where the proof composes

1. [FamilyRoute](../../formal/experimental/f0029/FamilyRoute.lean)
   uses [M2](f0029-family-checker.md) to recover the selected definitions
   from actual `resAt` and `fnDefs` hits and the layout from `Front.lay`.
   [FamilyNotes](../../formal/experimental/f0029/FamilyNotes.lean) adds
   an optional summary of writes to type, resolution and pattern tables
   to the existing derivations. `Segment.recordings` ties it to the
   checker log. `Segment.replay` retains its previous interface.
   [FamilyAnnotations](../../formal/experimental/f0029/FamilyAnnotations.lean)
   requires a present summary and includes subsequent model-reference
   writes. `ordinary_reads` uses proved emptiness of the specialization
   and expected-type tables. Routing and annotations apply to publish,
   tcommit and the four-predicate prepared export.
2. [FamilyDomain](../../formal/experimental/f0029/FamilyDomain.lean)
   proves `actor_domain` and `actor_choice` for an atom binder with its
   recorded type and empty atom bases. `arm_step` lifts these rules to
   the production step translator. The gate compiles the same
   [FamilyArm](../../formal/experimental/f0029/FamilyArm.lean) template
   unchanged on publish and tcommit. `translateChoice` reduces the
   outer choice to a typed `oneOf` over the carrier and translation
   of its tail. [M5](f0029-family-tcommit.md) covers tcommit's inner alternatives. Prepared
   starts with two coordinator alternatives before its worker choice.
3. [FamilyTranslated](../../formal/experimental/f0029/FamilyTranslated.lean)
   proves `translated` by composing method lookup, inlining, parameter
   binding, the guard and the record return. The instance uses one
   worker argument, two nullary tags and a pair of a map and an atom
   set. The guard tests the map entry or set membership. The return
   updates the chosen key and inserts the same worker into the set.
4. [FamilyOutcomes](../../formal/experimental/f0029/FamilyOutcomes.lean)
   proves `actor_elements` by induction and `choice_outcomes` by equality
   of the domain and pointwise equality of the actor computations.
   `actorAgreement` discharges the two binding sequences by kernel
   reduction for symbolic input and worker values. The existing
   [Body.preserves](../../formal/experimental/f0029/ModelLower.lean)
   connects the checked emission to source execution. No successor
   sorting, deduplication or permutation argument is needed.
   [tableEffect](../../formal/experimental/f0029/FamilyEffect.lean)
   separately reuses `Table.read` and `Table.store` to characterize
   enabled and blocked workers and prove the updated table represents
   the corresponding functional write.

The proofs also use kernel reduction for finite syntax and lookup facts
and concrete controls. They avoid reducing the whole production checker
or translation pass. A separate compatibility check compiled the unchanged
`InstanceBodies`, `InstanceInput` and `InstanceAnchor` from `34b7b5ebc`
against the shared modules with the tcommit export. This checks those
interfaces only. No instance-agreement module was forked.

## Breaking controls

| Check | Kernel result |
|---|---|
| [Blocked and mixed](../../formal/experimental/f0029/FamilySamples.lean) | Two sent rows and an empty set give a represented state with a false source observation, no successors and no fault. Recording only worker 1 gives one stutter. |
| Stutter and fault | Both workers recorded give two identical successors. With only row 0 present and waiting, its successor survives and the missing second row sets the fault flag. |
| [Guard and write mutations](../../formal/experimental/f0029/FamilyMutants.lean) | Removing the republish disjunct loses both stutters. Redirecting only the map key to worker 1 changes the first successor from the all-waiting state. Reversing the two distinct results or dropping a duplicate also disagrees with the source. |
| [Resolution mutation](../../formal/experimental/f0029/FamilyBadCall.lean) | At every positive size the original call translates. Redirecting only its resolution to `State::missing` gives the production missing-function error. |

The first three rows use two workers. The guard and write edits operate
on typed actions, with `unchanged` proving the unedited reconstruction
equals the translated action. The installed stalled fixture separately
tests the same guard edit in source. The kernel controls do not claim
production translation of the edited source files.

## Measurements at a0dd41859

One successful direct lane-wrapper invocation per new module and export,
using cached prerequisites and the stock toolchain. Seconds sum wall
times. Peak MB is the largest individual process peak, in decimal MB.

| Proof work | Builds | Seconds | Peak MB |
|---|---:|---:|---:|
| Shared routing, annotations and binder | 5 | 6.38 | 1,019 |
| Shared call, guard, terms and updates | 9 | 5.75 | 1,023 |
| Shared evaluation and redirection | 2 | 1.24 | 1,019 |
| tcommit routing, annotations and outer choice | 3 | 2.95 | 1,138 |
| prepared routing and annotations | 2 | 3.74 | 1,314 |
| publish routing, annotations and outer choice | 3 | 2.43 | 1,093 |
| publish through typed step | 5 | 10.51 | 1,185 |
| publish agreement and controls | 5 | 3.52 | 1,101 |

The 34 builds total 36.52 s, including 16.46 s specific to publish.
The nine modified M2 modules took another 9.47 s to rebuild. That is
their full build cost. No paired measurement isolates their overhead.
These figures exclude retries, cached dependencies, host installation
and driver execution. All 28 new printed axiom reports contained only
`propext`, `Classical.choice` and `Quot.sound`. The gate also runs
`Induction.audit` on the main results and controls.

For comparison, the accepted M2 host run of `experimental-record-test`
at `989b0adf6` recorded the following installed driver `wall_ms` values
with spock digest `fb0a750b5572287234debfe7f0d8c9fc028aa2d55e01112f20c551eca2e01e63`.

| Verdict | Inputs and elapsed milliseconds |
|---|---|
| Certified | tcommit 15,872 · prepared 25,112 · publish 12,371 |
| Incomplete, open obligation | premature 11,199 · stalled 5,937 |
| Incomplete, unsupported | wrong family 1,757 · function collision 1,742 · parameter collision 1,769 |

These are baseline observations. The installed test measures the existing
family verifier. The extra production agreement proof runs in the family
gate. Neither time predicts a change in installed verification latency.

## Remaining G4 estimate

Translation was composing by checkpoint 12. Agreement and controls
landed by 17. Using the [M1 counting method](f0029-family-agreement.md#remaining-g4-estimate),
publish's dispatcher and update account for 23 of 355 body nodes. The
remaining 22 bodies contain 332 nodes. The estimate below uses groups
that can share rules, since a path read and a nested quantifier have
very different costs.

| Remaining translation and evaluation | Bodies | Nodes | Forecast checkpoints |
|---|---:|---:|---:|
| Initializers with carrier map comprehensions, tags and empty sets | 3 | 22 | 6–12 |
| Guarded updates including coordinator actions, payload constructors, wider records and retained fields | 9 | 118 | 12–24 |
| Nested dispatch, branch order, aliasing and fault accumulation | 2 | 25 | 6–12 |
| Predicates and helpers including quantifiers, Boolean calls and message membership | 8 | 167 | 16–32 |
| **Total** | **22** | **332** | **40–80** |

The first shared path through a typed step took 12 checkpoints, then
five for evaluation and controls. Allow roughly one more such cycle
for update variants and one to two for the Boolean bodies. The smaller
groups can reuse the binder and record rules. The upper bounds allow
for explicit environment and evaluation lemmas where the per-worker
definitional equality no longer suffices. Test tcommit's nested choice
and quantified helpers next, before generalizing the four-field layout.

This revises the earlier 52–104 translation and semantics forecast to
**40–80 still to go**. Retain 24–60 for endpoint assembly and F0028
(including generated checks, ordered requests and progress), 24–56 for
[SI-05](https://github.com/vrai-lang/vrai/issues/551) and 16–40 for
production comparison, integration and review. That gives **104–236
remaining G4 checkpoints** on this every-N scope. These are planning
ranges, excluding review wait time. Empty specialization tables on the
three exports leave the general specialization-independence theorem
open. Full corpus and seeded differential testing and human review
remain required.
