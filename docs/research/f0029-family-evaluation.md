# F0029 · shared family evaluation (#578)

[FamilyAgreement](../../formal/experimental/f0029/FamilyAgreement.lean)
now supplies `initialAgreement`, `allOutcomes` and `observationsAgreement`
for publish, tcommit, bounded publish and strengthened prepared. All four
use the same file without family branches. These are the three evaluation
fields of [OutcomesAgree](../../formal/experimental/f0029/FamilySafetyTransfer.lean).
The existing production checker, translation, induction and safety transfer
remain responsible for their parts of each `ElabSafe` proof. Prepared
still means the four-request [strengthened model](f0029-family-prepared.md).

## What the kernel checks

1. Abstract copies of the size-two actor set in both the evidence emission
   and the production terms to a variable. This only proposes two templates.
   The source and target shape lemmas separately require that substitution
   reconstruct the actual terms for arbitrary size. A coincidentally equal
   constant or a conflicting name cannot justify skipping this step.
   The `domain_shape` tactic exposes constructors and rewrites the typed
   domain with `actor_elements`. The kernel checks the resulting equality.
2. [FamilyTemplate](../../formal/experimental/f0029/FamilyTemplate.lean)
   proves substitution for a domain with a fixed successful value in every
   environment. It respects binder shadowing. `ordered_eval` regroups flat
   alternatives into the emitted right-associated form at every binder.
   It preserves the full list and the accumulated fault flag. It neither
   sorts nor removes candidates.
3. [AEq](../../formal/Pipeline/Pipeline/Lowering/AEq.lean) checks the two
   templates under the defined domain variable and, for steps and
   predicates, `self`. `outcomes` and `readings` transport its soundness
   through substitution. `checkPreds` requires matching lengths and checks
   each corresponding expression in order, including the generated bound.
   The result compares the complete lists of evaluation results for arbitrary
   input values. This includes malformed and invariant-violating states.
   Failure to establish a shape or comparison leaves a proof obligation.
   It does not establish a model violation.

The [mixed-choice control](../../formal/experimental/f0029/FamilyTemplateControls.lean)
has a fault between returns and a duplicate successor. Regrouping succeeds.
Reordering results, dropping a duplicate and suppressing only the fault
all fail comparison. The family controls also reject the stalled and
redirected worker, the missing abort guard, changed bounds, four prepared
occurrence corruptions and a wrong coordinator message. The production
counterexamples are separate proofs about reachable executions.

## Cost at 4a4d2b8bb

Counts are physical source lines and top-level `theorem` declarations per
family against `71d889896`. Count the gate leaves from `FamilyArm` through
`FamilyGoals` plus the positive endpoint and that family's tests. Include
the old family-specific `FamilyAgreement` for both worker builds. Omit
common assembly, induction and precompiled modules in both columns.
A leaf used by two families counts in each row. The final column counts
handwritten evaluation-agreement proofs and their specialized helper
lemmas, excluding endpoint corollaries, concrete results and tests.

| Family | Before lines / theorems | After lines / theorems | Specialized agreement theorems |
|---|---:|---:|---:|
| publish | 1,365 / 87 | 1,246 / 78 | 8 → 0 |
| tcommit | 1,225 / 75 | 1,081 / 68 | 8 → 0 |
| bounded_publish | 1,160 / 71 | 1,025 / 60 | 8 → 0 |
| prepared | 1,760 / 107 | 1,590 / 97 | 10 → 0 |

The shared replacement costs 406 lines and 16 theorems once, then 122
lines and 14 theorems compiled unchanged per family. The latter includes
two existing production and anchor corollaries. Concrete initialization
results and publish's worker order remain available to the tests. Family
translation terms and proofs are still handwritten, the subject of
[#579](https://github.com/vrai-lang/vrai/issues/579).

Local runs used sequential guarded Lean 4.37.0 processes, one thread.
For the shared proof measurement, compile the identical agreement module
against a cached aggregate of each translation through `FamilyFrontend`.
The broader measurement sums three invocations per row, starting at
`FamilyArm`, then agreement, then transfer through the endpoint and controls.
Only scratch import names and module boundaries changed. Annotations,
induction dependencies and the common modules were cached. Times are
wrapper wall seconds and peaks are maximum per-process MB (decimal).
These are local proof costs, excluding queue time, export, installation
and driver execution. The separate-module host gate is
`experimental-family-passes`.

| Family | Earlier evaluation modules, s / MB | Shared agreement, s / MB | Local build, s / MB | Axiom reports |
|---|---:|---:|---:|---:|
| publish | 3.09 / 1,575 | 4.14 / 1,129 | 34.18 / 1,235 | 50 |
| tcommit | 3.62 / 1,177 | 6.62 / 1,234 | 45.08 / 1,236 | 50 |
| bounded_publish | 5.35 / 1,583 | 4.39 / 1,130 | 38.87 / 1,240 | 41 |
| prepared | 11.77 / 1,858 | 30.17 / 1,515 | 106.48 / 1,527 | 72 |
| premature | unmeasured | 28.10 / 1,508 | 94.21 / 1,527 | 63 |
| bad_stamp | unmeasured | 4.13 / 1,131 | 35.94 / 1,240 | 35 |

The earlier samples use the stored local runs of the original worker
agreement, initial outcome and recorded evaluation modules, tcommit's
observation and step modules, and prepared's initial outcome, observations,
actor and step modules. Module boundaries and host contention differ.
These are indicative costs. In particular, the shared proof for prepared
costs about 18 more seconds than the old evaluation group. The gain is
zero additional evaluation proofs for a supported family. The new common
template compiled once in 4.11 seconds at 1,083 MB.

The two negative builds retained the one-step `all_prepared` violation
and the generated-bound-only initial violation respectively. The local
checks produced 311 family reports and five common reports. All 316
used only `propext`, `Classical.choice` and `Quot.sound` or a subset.
These counts exclude cached prerequisites.

## Integration with #520

Follow the [family gate](../../formal/experimental/f0029/justfile) for build
order. The receipt owner must refresh template pins after merging the
reviewed files. No installed manifest, checker or signed claim changes here.

* Compile `Pipeline.Lowering.AEq` after `Pipeline.FreeVars` and compile
  `FamilyTemplate` after `FamilyOutcomes` in the common modules. Drop
  `FamilyGuardOutcomes` and `FamilyOrderedOutcomes`. Include the new
  common dependency in the module inventory. `FamilyTemplateControls`
  is a test.
* The per-family suffix starts with `FamilyInstance FamilyChecks FamilyGoals`.
  Insert `FamilyAgreement` directly after `FamilyFrontend`, before
  `FamilyOutcomeTransfer`, in all four builds. Keep the remaining suffix
  through `FamilyElabSafe` and the corresponding positive endpoint.
* Publish and bounded publish drop the earlier `FamilyAgreement` and
  `FamilyRecordedEval` from the record prefix. Tcommit ends its prefix
  with `FamilyTranslated FamilyPairGoal`. Prepared ends with
  `FamilyPairGoal FamilyPreparedPair FamilyPreparedQuant`.
  The old observation, actor and evaluation modules are gone.
* Keep `FamilyGoals = FamilyOneGoal` except for prepared, which uses
  `FamilyPreparedGoals`. Keep the [M7 aliases](f0029-family-prepared.md#m82-integration)
  for initialization and induction.

Candidate SHA-256 values below use the logical keys from
`production.py` on the driver branch. Each value hashes the compact
sorted JSON map of logical names to source SHA-256 hex digests.
Include `DriverSelect`, `ParametricInput`, the family's two induction
modules under their source names, `DriverUniversal`, the gate leaves
from `FamilyPasses` through `FamilyElabSafe` and the positive endpoint.
Exclude test leaves and common precompiled modules. The endpoint checker
has its own pin. Recompute after integration, particularly if other
lanes changed any of these files.
The four digests were also reproduced from the gate's actual source
aliases and positive module lists on this branch.

| Family | Source for FamilyInstance | Endpoint | Keys | Candidate template digest |
|---|---|---|---:|---|
| publish | FamilyNoTypeCheck | FamilyPublishSafe | 43 | `d2edfc4680f4d74fc0c56d7d838748fc5b4652069c18634570af86bf0b78764c` |
| tcommit | FamilyCommitGoal | FamilyCommitSafe | 41 | `265919e57cfbda36c0261aac68215803870bb0b1ad0bbbfa10efca78932bdaa4` |
| bounded_publish | FamilyPairRanges | FamilyStampSafe | 43 | `41a3998eaa052c29bd35bec7f602b3d7bd3c2dda2d01a513553c53045a4ef146` |
| strengthened prepared | FamilyPreparedDecision | FamilyPreparedSafe | 50 | `6a08db72f41562895d69ae871362615cf3f90e91ef32182b4a4a2a934b6666be` |
