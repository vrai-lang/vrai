# F0029 · shared family evaluation (#578)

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

| Family | Source for FamilyInstance | Endpoint | Keys | Candidate template digest |
|---|---|---|---:|---|
| publish | FamilyNoTypeCheck | FamilyPublishSafe | 43 | `d2edfc4680f4d74fc0c56d7d838748fc5b4652069c18634570af86bf0b78764c` |
| tcommit | FamilyCommitGoal | FamilyCommitSafe | 41 | `265919e57cfbda36c0261aac68215803870bb0b1ad0bbbfa10efca78932bdaa4` |
| bounded_publish | FamilyPairRanges | FamilyStampSafe | 43 | `41a3998eaa052c29bd35bec7f602b3d7bd3c2dda2d01a513553c53045a4ef146` |
| strengthened prepared | FamilyPreparedDecision | FamilyPreparedSafe | 50 | `6a08db72f41562895d69ae871362615cf3f90e91ef32182b4a4a2a934b6666be` |
