# Production correspondence for generated record proofs

## Checkpoints 1 to 4

The first input is the sealed `lockage` export from the
[independent variation](f0029-record-generator.md#independent-variation-first-sealed-run).
The input SHA-256 is `e82112ec9e5979ea8a87b7a33c1b5c94619ebfa12139aa4027efe1feecef7312`.
The original host receipt stays read-only. The `stage` recipe in the
generator justfile takes the retained check directory and a fresh family
directory. Rebuild the structural leaves through `DriverUniversal` there.
The [realized justfile](../../formal/experimental/f0029/realized/justfile)
then stages the family, generator and shared module paths in a fresh
directory. Its `leaf` recipe emits each direct guarded invocation.

1. The structural proof and production request agreement recompiled on
   this input, including the original two-boat anchor. Neither implies
   successful production translation.
2. Unchanged `FamilyTemplate`, `ReceiptPattern` and `ReceiptGenerated`
   passed in sequence with cached shared dependencies. The eight printed
   axiom reports used only `propext`, `Classical.choice` and `Quot.sound`.
   The largest leaf peak was 1311.9 MiB. The production run at size two
   proposes data. The kernel checks the template comparison and
   `Generated.correspondence` proves `OutcomesAgree` for every positive
   size, covering ordered initial states, successors with multiplicity,
   predicate evaluations, faults and the deadlock policy.
3. The remaining premise of `Generated.production` is
   `∃ t, Tr.accept (graphAt n) request.2 = .ok t ∧ t.meaning.model = candidate n`.
   A successful anchor run alone cannot supply this premise.
4. The table identifies which derivations can come from the source
   and which dependencies must be removed from the old production path.

| Stage | Existing proof inputs | Plan for the resized graph |
| --- | --- | --- |
| Declarations | `FamilyPasses` computes the schema and ordered method headers | Apply the existing compositional declaration rules to arbitrary labels. |
| Bodies and effects | `FamilyDispatcher`, `FamilyInit`, `FamilyActions` follow the selected syntax with checker introduction rules | Elaborate their derivations against this export. Use `FamilyChecked` to join segments in source order, check pending work and recursion. |
| Recording | `FamilyRoute` and `FamilyAnnotations` replay the same program | Extract type and resolution notes and the selected behavior from the successful checker state. |
| Translation | Existing examples supply hand-written typed terms, branch indices and scoped names | Infer terms from applications of the production translation rules at the recorded sites. Check the resulting actions and ordered requests against the candidate. |
| Endpoint | `FamilyComponents` through `FamilyFrontend` use the translated pieces | Reuse the plain-model assembly, prove successful acceptance and model equality, then apply `Generated.production`. |

## Checkpoints 5 to 8

The first three stages compiled for `lockage` without any edits to their
templates. The sealed output directory supplied only the exported graph,
model and family selection. The checker derivations are constructed at
elaboration time. Their indices are the actual expressions from the
method headers. The rules prove equations about the production checker,
including the mutable log and declaration tables.

* `FamilyPasses` proves the type and callable declaration passes on
  arbitrary labels. `FamilyDispatcher` generates the selected next body
  and its call edges. `FamilySetup`, `FamilyInit` and `FamilyActions`
  derive the remaining bodies by applying introduction rules to the
  syntax, including all five moves and both predicates.
* `FamilyChecked` proves successful `Check.run false` and
  `Check.checkModelInfo` with no success premise. The body segments
  must cover the exact declaration order, use distinct recording sites
  and pass the recursion check on the graph extracted from those segments.
* `FamilyRoute` and `FamilyAnnotations` identify the behavior, state
  layout, types and resolutions read by translation.
  [`recordedProgram`](../../formal/experimental/f0029/realized/RecordedProgram.lean)
  ties this information to the same successful run by determinism.
  `RecordedProgram.drained` gives an empty pending queue after recording.
* `generatedAction` extracts an actual `Check.stepBlock` derivation
  between its prefix and suffix of checked declarations. `checkedMove`
  instantiates it on the first move between initialization and next
  (`enter` here) for every positive size. The only input premise is
  positivity. This is a checker action derivation. Production action
  translation by `stepActOf` remains open.

The [checker gate](../../formal/experimental/f0029/realized/justfile)
takes the retained check directory and the cached generator and shared
module directories. The gate rebuilds the per-input leaves in a fresh
directory. The following local measurements sum the wall times of the
successful direct guarded commands. Peak is the maximum individual RSS.

| Leaves | Seconds | Peak MiB | Printed axiom reports |
| --- | ---: | ---: | ---: |
| Structural probe through DriverUniversal | 22.14 | 1233.4 | 17 |
| Domain template and outcome comparison | 4.96 | 1311.9 | 8 |
| Checker through FamilyAnnotations | 64.48 | 2002.2 | 14 |
| RecordedProgram | 3.28 | 1580.3 | 3 |

All 42 reports passed the standard axiom audit. These costs exclude the
cached dependencies, installed CLI and failed development attempts.
`FamilyActions` took 33.57 s, the largest individual cost. A first
attempt to project the pending queue from a concrete state timed out at
2.5 million heartbeats after 66.11 s. Applying the reference-preservation
lemma to an abstract state before specializing it fixed that timeout
under the same limit. No whole checker pass is reduced in the kernel.

The checkpoint used no per-model Lean scripts, expected expressions,
new checker or translator, special model dispatch or additional trusted
assumptions. The remaining work is to infer typed translation results
from the recorded sites and production rules, preserve both requests in
order and identify the accepted model with `candidate n`. There is no
unconditional production safety theorem for this input yet.

## Checkpoint 12, ordered production actions

The same proof generator derived both the parameterized map update in
`enter` and the global scalar update under a universal guard in `raise`.
It also derived the other three calls in the same run.
[`derivedStep`](../../formal/experimental/f0029/realized/DerivedMoves.lean)
uses the length of the exported branch list and builds an ordered
`Arms.cons` proof with one subproof per position. Each invocation
discharges the actual recording, definition, parameter, signature and
binding premises of the production call rules. The rules for expressions
and writes infer their typed outputs. A local tactic reads missing constructor
fields from leaf equations (including projections and injections) and the
kernel rechecks the equations. The quoted destination layout has its own
equality proof. Neither the model name nor the proposed action participates
in this derivation.

[`orderedStep`](../../formal/experimental/f0029/realized/DerivedStep.lean)
proves production `stepActOf` success on the recorded program at every
positive size. Only after synthesis does `nextShape` identify its action
with the generated template. This equality retains all alternatives,
including repetitions. The separate structural correspondence theorem
covers evaluations and faults. Initialization, both ordered requests,
type predicates and production acceptance remain open at this checkpoint.

The nine additional guarded leaves took 110.71 s total, peaking at
1591.3 MiB. Branch proof synthesis took 97.36 s. The expanded checker
gate has 53 standard axiom reports. These are incremental compilation
costs on cached dependencies, excluding development attempts and the CLI.
A layout attempt timed out at 3 million heartbeats. Proving the two
table projection identities first brought the layout leaf to 3.98 s
under a 240,000 heartbeat limit.

## Checkpoint 16, production safety on lockage

The remaining premise is discharged. The unchanged
[`ReceiptRealized`](../../formal/experimental/f0029/bridge/ReceiptRealized.lean)
now proves `F0029.Bridge.Generated.everyPositive` on this export.

```lean
(n : Nat) → 0 < n → ElabSafe (Tr.Frontend.tr (graphAt n)) request.2
```

`originalVerdict` covers the original two-boat export. The proof applies
to the selected graph exported by the installed driver. Its only
numerical premise is positivity. It requires no assumed successful
checker run, translation, or search, and no additional user invariant.
The installed driver still issued a structural result in the sealed run.
This gate proves the production theorem separately on that retained input.

* `DerivedInit` infers the typed initializer in field order, including
  the map binder and its domain. `DerivedPredicates` derives each
  `statePred` and `refName` in request order, including `property` and
  `strengthening`. `DerivedGoals` uses the checked ordered equality to
  carry the typing proofs over to the proposal.
* `DerivedRanges` uses the production record, map, carrier and variant
  rules to show that `typeOkOf` returns `none`. A generated predicate
  would need its own derivation. The gate cannot silently omit one.
* The staged `FamilyGoals` imports the generated derivations. Shared
  `FamilyComponents` through `FamilyFrontend` compile unchanged. They
  preserve the generated and requested occurrences, deadlock setting,
  selected behavior and state layout through `trModel`, `trFull` and
  `Tr.accept`. `Generated.realized` identifies the resulting model with
  the proposed one. `Control.acceptedOutcomes` gives exact outcomes for
  that accepted model, including order, multiplicity, faults and all
  input states. The generated branch witnesses are proof data only.
* [Controls](../../formal/experimental/f0029/realized/RealizationControls.lean)
  independently empty the actor domain, negate actor guards, reverse the
  ordered predicates and invert the deadlock flag. Each change rules out
  the proposed model as the actual production result for every positive
  size. The first three also fail the template comparison. Policy is
  checked separately by `OutcomesAgree`. A rejected translation claim
  makes no assertion of a reachable protocol violation.

The final 17 guarded leaves took 75.68 s and peaked at 1237.2 MiB.
Predicate derivation took 32.20 s and initialization took 13.63 s.
The 49 successful leaves through the controls totaled 281.25 s, with a
peak of 2002.2 MiB. Of that total, 259.11 s followed the local structural
build, including 186.39 s after checkpoint 8. All 84 printed reports
passed the three-axiom audit. The [checker recipe](../../formal/experimental/f0029/realized/justfile)
rebuilds the full sequence from the retained export with cached shared
dependencies. These are local leaf measurements, excluding staging,
failed attempts and cold dependency builds. The earlier 57 s installed
structural measurement includes CLI work, so the marginal installed cost
still needs a paired measurement.

This checkpoint covers the first family only. Barrier reuse, installed
automatic selection of this endpoint and independent acceptance remain
open. No signed claim or earlier challenge score changed.

## Checkpoints 17 to 20, frozen barrier reuse failed

The first unchanged run at `87b5468aa80f1d3bc4959290d7c9cda9ef730fc1`
failed. The [barrier regression](../../formal/experimental/f0029/fixtures/barrier/safe.spock)
had SHA-256 `a448dea317250bb59e5db2a5a95b13b9474c60f6fcaacdf6f26af6d3be88de5b`.
The retained installed export for `example` with carrier `Peer` had
`surface.json` SHA-256 `9e37a5cb2893048acdf9a2130727229c54a37705b0710af74baf6b78f88603aa`.
The original whole-family challenge result remains a failure.

The direct guarded leaves ran sequentially in checker recipe order in a
fresh directory, using the same cached dependencies as lockage. The first
30 passed, including all seven structural preservation obligations,
production template comparison, checker acceptance, recording, layout and
call rules. Leaf 31, `DerivedMoves`, exited 1 after 224.95 s. Total leaf
time was 409.02 s and maximum individual RSS was 2477.9 MiB. The guard
did not interrupt the run. The first-result manifest has SHA-256
`fc2106124b0df5e49aab3faf103516d8ef0a5c11f564aa3f86911d289b04d021`
and the failing log has SHA-256
`3655774bfae26a89748203ef87587b7161c99b519f299f929737e9541a9d8c69`.

At `DerivedMoves.lean:45`, two expression derivations remained open.

| Call | Open term | Existing production rules missing from synthesis |
| --- | --- | --- |
| `start` | `y in self.booted` under the universal quantifier | `FamilyOperators.member_term` |
| `boot` | `self.booted \| {x}` in the second column | `FamilyOperators.union_term` and `FamilyWrites.singleton_term` |

The missing update value also prevented construction of the record tuple.
The audit rejected `derivedStep` with `sorryAx` in the failing elaboration.
The preceding 49 axiom reports were standard. The run stopped there.
Initialization, predicates, acceptance and corruption controls were
unreached. There is no production safety certificate or violation from
this run. No generator edits or retries preceded this report.

For reassessment, the smallest extension appears to be connecting those
generic rules and `FamilyInitialMap.empty_term` for the empty-set initializer
to the existing synthesis tactic. The latter is a predicted gap. Later
stages still require verification. This would be a subsequent development
run, separate from the frozen result.

The audit recipe now checks its 19 required declarations silently and
requires 84 distinct standard reports. On the retained lockage logs the
old recipe repeated 19 lines. The revised audit passed without repeating
any and rejected a copy with one declaration replaced by a duplicate.
