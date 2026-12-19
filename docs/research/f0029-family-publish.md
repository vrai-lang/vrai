# G4 M4 · production safety for publish.workers

[FamilyPublishSafe](../../formal/experimental/f0029/FamilyPublishSafe.lean)
specializes [FamilyElabSafe](../../formal/experimental/f0029/FamilyElabSafe.lean)
to the unchanged
[publish fixture](../../formal/experimental/f0029/fixtures/publish.spock).

```lean
theorem publishElabSafe (n : Nat) (pos : 0 < n) :
    ElabSafe (Tr.Frontend.tr (graphAt n)) "workers"

theorem rawElabSafe : ElabSafe (Tr.Frontend.tr raw.1) raw.2
```

The first theorem requires only positivity. [graphAt](../../formal/experimental/f0029/ParametricInput.lean)
replaces the worker labels in the selected model. The second theorem
uses the original two-worker graph and selection read from the export.
[originalExport](../../formal/experimental/f0029/FamilyFrontend.lean)
proves the induction view equals that input and has no auxiliary requests.

[Production ElabSafe](../../formal/Pipeline/Pipeline/Surface/Verify.lean)
requires successful frontend meaning, a plain model and `Pipeline.Safe`.
The theorem starts at the exported Lean graph. Parsing, the exporter
binary and the installed supervisor are outside the kernel statement.

## Proof path

- [initialReady](../../formal/experimental/f0029/FamilyInitialOutcome.lean)
  derives initialization from the production map comprehension, empty set
  and record return. Both interpreters give one total all-waiting map
  paired with an empty set, with no fault.
- [M3](f0029-family-update.md) supplies the production next action,
  ordered successors, duplicates and fault agreement for every input.
- [recordedTranslation](../../formal/experimental/f0029/FamilyRecordedTr.lean)
  resolves the predicate through the actual recorded reference and definition.
  [observationsAgreement](../../formal/experimental/f0029/FamilyRecordedEval.lean)
  compares the full list of evaluation results at every value. The universal
  quantifier uses the same worker domain and pointwise equal evaluations
  under the two binders, including false and error results.
- [noTypeCheck](../../formal/experimental/f0029/FamilyComponents.lean)
  uses [noRangeAt](../../formal/experimental/f0029/FamilyNoTypeCheck.lean) and
  proves `Tr.typeOkOf` returns `.ok none` on the final state. The
  [range rules](../../formal/experimental/f0029/FamilyRanges.lean)
  follow production `tyOk` through the state struct, the map's key and
  value, and the set element. Atoms and the two nullary tags contribute
  no range tests. The model still has its full `Model.Typed` proof.
- [components](../../formal/experimental/f0029/FamilyComponents.lean)
  ties these facts to one checker state. [translatedFull](../../formal/experimental/f0029/FamilyFullTr.lean)
  proves exact `trModel` and `trFull` results. [requestAgreement](../../formal/experimental/f0029/FamilyAcceptedFull.lean)
  checks `State::recorded`, the display name `recorded`, the singleton
  predicate list and enabled deadlock checking. Empty effects discharge
  handle discipline. Production `tr_meaning_of_accept` supplies the
  meaning of `Tr.Frontend.tr`.
- [OutcomesAgree.safe_iff](../../formal/experimental/f0029/FamilySafetyTransfer.lean)
  transfers safety between a plain model and a source with equal assumptions,
  initial results, successors, observations and deadlock policy.
  [productionIff](../../formal/experimental/f0029/FamilyOutcomeTransfer.lean)
  instantiates it for publish. [everySize](../../formal/experimental/f0029/RecordStep.lean)
  supplies source safety. Uniqueness of the `Machine.produce` result
  identifies its witness with the same size-specific source.

## Negative controls

[Predicate cases](../../formal/experimental/f0029/FamilyPredicateCases.lean)
distinguish a false first row, which skips a missing row, from a true
first row followed by a missing row, which faults.
[Safety controls](../../formal/experimental/f0029/FamilySafetyControls.lean)
prove `¬ Safe` at two workers for four edits to the returned model.

| Edit | Failure |
|---|---|
| Remove all initial alternatives | No initial state |
| Add a failing initial alternative | A successful candidate remains, but the fault flag is true |
| Redirect the map key only | One step reaches a state where `recorded` is false |
| Remove the republish disjunct | Two steps reach a complete state with no successor |

These controls mutate the model after translation. The separate installed
source edit for stalled publish leaves an open preservation obligation.
[Request controls](../../formal/experimental/f0029/FamilyRequestControls.lean)
prove that removing the invariant and disabling deadlock leaves a weaker
safe model. For every positive size, exact agreement rejects either edit
individually and also rejects inserting a spurious true predicate.

## Measurement and acceptance

At `055f80e14`, the following are sums of wall times for one successful
direct lane-wrapper build per module with M3 prerequisites cached.
Peak is the largest single-process peak in decimal MB.

| Stage | Modules | Seconds | Peak MB |
|---|---:|---:|---:|
| Initialization | 4 | 2.63 | 1,078 |
| Predicate, range checks and shared components | 9 | 14.69 | 1,201 |
| Production model and frontend | 7 | 4.09 | 1,082 |
| Safety transfer and controls | 5 | 2.84 | 1,069 |
| Extra production dependencies | 21 | 9.79 | 513 |
| Record induction templates | 2 | 1.34 | 1,068 |

The 25 new modules took 24.24 seconds in total. Including the extra
dependencies and rebuilt induction templates gives 35.38 seconds.
The largest individual proof cost was 7.40 seconds for the quantified
body. These sums exclude development retries, driver execution and
installation. A concrete predicate-entry reduction was stopped at 60 s.
A direct type-unit lookup exhausted two million heartbeats. The final
proofs isolate predicate entry and transport the type-unit table across
model lowering. All 32 new axiom reports and the rebuilt `everySize`
report used only `propext`, `Classical.choice` and `Quot.sound`.

The two host recipes live in the [experimental justfile](../../formal/experimental/f0029/justfile).
`experimental-family-passes` builds the production theorem and the
record induction on the same export. `experimental-publish-test`
runs the installed record suite, checks the publish receipt's subject,
and compares the installed export, selection and four proof templates
with the completed gate. The accepted M3 baseline measured 11,678 ms
for certified publish and 5,595 ms for incomplete stalled publish.

The installed CLI still issues an **experimental parametric induction
receipt**. The additional production theorem is checked separately by
the family gate. No signed claim, production checker or receipt format
changes. [M5](f0029-family-tcommit.md) shares the assembly with tcommit.
The prepared family, [SI-05](https://github.com/vrai-lang/vrai/issues/551),
F0028, the production differential and human review remain open.
