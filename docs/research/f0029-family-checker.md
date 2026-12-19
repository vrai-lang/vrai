# G4 every-N production checker acceptance and resolution

The experimental driver still relies on the production checker.
This step extends [selection agreement](f0029-family-agreement.md)
on the same three exported inputs. For each input and every positive
carrier size, `checkerAcceptance` proves that `Check.run false` succeeds
and that `Check.checkModelInfo` returns the selected model's ordered
invariants and deadlock policy. Neither success is a hypothesis.

## What the kernel checks

[FamilyPasses](../../formal/experimental/f0029/FamilyPasses.lean) imports
the driver's `ParametricInput`. One template checks tcommit, prepared and
publish without model-specific Lean. Prepared adds three predicates and
requests all four on the unchanged two-phase commit implementation.
Tcommit has one request and explicitly disables deadlock checking.
The other two use the default policy. Sizes include the source anchor
by `ParametricInput.original`.

* `typedAt` constructs the state after `declareTypes`, `declareConsts false`,
  `checkGivens` and `defineTypes` for arbitrary label lists. The type
  indices depend on declaration order. Consuming the single atom binding
  populates the atom table separately. `FamilyFields` and `FamilyDefine`
  follow the production fragment proofs for scalar types and ordered
  fields, adding map and set columns and variant payloads.
* `tablesAt` also executes `declareCallables`, `declareDerived`,
  `declareSpecs` and `defineConsts`. It reuses the fragment's signature,
  item extraction and `FragmentSpecs.declare_derived` proofs. Explicit
  parameters can include the carrier. This scope uses one root unit,
  direct model settings, no specs, no derived fields and no constants.
  `tableIdentity` proves identical type-name, callable and definition
  lookups for every key across sizes, including absent keys.
* `selectedTables` connects the selected model to this prefix for every
  positive size. It equates the actual run with the remaining production
  computation starting at `defineCallables`. Separately, it runs
  `lowerModel false` on the declaration state. The result has exactly the
  ordered invariant keys and deadlock policy. For each init, next and
  invariant occurrence with a distinct path span, `resolve_all` proves
  the recorded `resAt` key, the unit-zero `fnDefs` entry and the actual
  `Tr.refFn` result against the source declaration. `resolutionIdentity`
  compares these recorded keys and resolved functions across sizes.
* `ownerControl` moves declarations to another owner while keeping
  references unchanged. `tableControls` starts with positive links, then
  corrupts each recorded key or erases its definition. Both mutations
  break agreement. Erasure also makes `Tr.refFn` fail. The collision
  lemma uses the driver's label inventory. The installed record tests
  exercise both a free function and a parameter named w3.

## Measurements and gate

The earlier whole-pass attempt reached the 16 GiB limit. With the
compositional proof, the shared `FamilyDefine` module took 0.56 s and
about 488 MB peak. The largest shared step, `FamilyRefs`, took 20.97 s
and 1,411 MB peak. Building the 63 additional production dependencies
took 62.58 s total. Single direct lane runs with cached inputs and imports
gave the following declaration template costs. These exclude installation.

| Input | Wall seconds | Peak MB |
|---|---:|---:|
| publish | 0.98 | 1,088 |
| tcommit | 1.15 | 1,137 |
| prepared | 1.75 | 1,337 |

The per-input axiom audits allow only `propext`, `Classical.choice` and
`Quot.sound`. The `experimental-family-passes` recipe in
[the experimental justfile](../../formal/experimental/f0029/justfile)
takes the lane runner, completed driver modules, the surface dump binary
and a fresh output directory. It builds in a private copy so the installed
driver and its claims stay unchanged. Run `experimental-record-test`
separately for installed behavior.

## Body checking and recursion

The production checker runs `defineCallables` between declarations
and model lowering. [FamilyBodyEntry](../../formal/experimental/f0029/FamilyBodyEntry.lean)
reuses `FragmentBodies.bodyLoop` and the production body checker.
It supports a receiver with an additional parameter, as needed for
the selected carrier. [FamilyBodies](../../formal/experimental/f0029/FamilyBodies.lean)
proves that a sequence of successful block derivations updates only the
specified recording, call and monomorphization fields. It preserves the
declaration tables, root scope, model and empty pending queue.

[FamilyRecursion](../../formal/experimental/f0029/FamilyRecursion.lean)
proves that a bounded worklist check on the recorded calls suffices for
the actual `markRecursion` pass. It handles nonempty calls, repeats and
arbitrary hash-table enumeration order. The sufficient check starts at
every header, which also excludes recursive functions. Controls cover
an acyclic graph, an indirect action cycle and insufficient fuel.
[FamilyFinish](../../formal/experimental/f0029/FamilyFinish.lean) composes
empty queues, error selection, model lowering and recursion with the
body pass. These are conditional composition theorems.

The shared [FamilyDispatcher](../../formal/experimental/f0029/FamilyDispatcher.lean)
template proves `nextChecked` for all label lists. The selected `next`
passes the actual `Check.defineCallable` starting from the declaration
state. `nextVisit` can start after other bodies when its expression spans
are free. It checks atom binders, nested alternatives, receiver and local
reads, method lookup and argument types. It records the resulting call
edges in order. The selection comes from the model's next reference.
No protocol names appear in the proof rules.

The host gate and independent review passed for the declaration and
lowering milestone at efd66aaa3. The extended gate adds
`FragmentBodies`, the shared body lemmas and `FamilyDispatcher`.
Direct kernel runs on cached inputs gave these results for the latter
module. The axiom audits for `nextChecked` and `assemble` reported only
the three axioms above.

| Input | Wall seconds | Peak MB | Proved bodies | Bodies before / after next still needed |
|---|---:|---:|---:|---:|
| publish | 1.37 | 1,033 | 1 of 4 | 2 / 1 |
| tcommit | 1.67 | 1,045 | 1 of 7 | 5 / 1 |
| prepared | 4.99 | 1,129 | 1 of 13 | 8 / 4 |

These timings use generic entry and scope transport lemmas. Comparing
fields of fully specialized declaration states during elaboration
exceeded 120 CPU seconds on tcommit. A reduced heartbeat diagnostic
isolated the comparisons before the action derivation. The revised proof
transports the facts before specializing the state.

## Completing the body pass

[FamilyEvidence](../../formal/experimental/f0029/FamilyEvidence.lean)
composes individual checker transitions. Each transition records its
expression sites and outgoing calls. The proof threads the actual log
through sibling expressions and keeps the declaration tables fixed.
The right operand of a comparison goes through `exprInnerAt`. A shorthand
payload field uses a local path read without a separate expression site.

[FamilyInit](../../formal/experimental/f0029/FamilyInit.lean) checks
initialization, including map comprehensions over the carrier, variant
values and empty sets. [FamilyActions](../../formal/experimental/f0029/FamilyActions.lean)
derives the other actions and predicates from their syntax. This covers
guards, updates with a base record, one- and two-variable quantifiers,
set operations, comparisons and calls to Boolean helpers.
[FamilyInfer](../../formal/experimental/f0029/FamilyInfer.lean) proves
that a list of registrations predicts the checker constructor lookup.
This matters for the unannotated pair of tags in tcommit's abort guard.

[FamilyChecked](../../formal/experimental/f0029/FamilyChecked.lean)
joins the 21 additional body occurrences with the three existing
dispatchers. `sourceOrder` checks exact coverage against each export.
`distinctSites` checks recorded type sites across the whole program.
`safeGraph` checks all headers against the calls produced by the
derivations. Its bound of 16 worklist iterations suffices on these inputs
and is below the production recursion limit. It does not bound carrier size.

`checkerAcceptance` applies `acceptAt` to this evidence. The resulting
`Accepted` witness includes preservation of the selected model and
resolution of every requested reference at the final checker state.
`finalIdentity` compares callable and definition lookups for every key
and both `resAt` and `Tr.refFn` for each reference across positive sizes.
`finalControls` repeats the corruption and deletion tests on those
actual end states. The owner and label controls remain at declaration
selection and label generation respectively.

The eight new shared proof modules took 8.19 seconds total in direct
lane runs with cached prerequisites. The table sums the additional
per-input modules (`FamilySetup`, `FamilyInit`, `FamilyActions` and
`FamilyChecked`). Peak MB is the highest single process peak.

| Input | All bodies proved | Additional seconds | Peak MB |
|---|---:|---:|---:|
| publish | 4 of 4 | 4.17 | 1,130 |
| tcommit | 7 of 7 | 6.70 | 1,348 |
| prepared | 13 of 13 | 23.82 | 2,663 |

The 12 new per-input axiom reports contained only the three axioms
listed above. These measurements exclude the host install and record
tests. The previous dispatcher figures describe the earlier checkpoint.

## Remaining boundary

This is a kernel gate for the experimental driver's exported inputs.
The proof template requires an initializer first, the selected dispatcher,
and predicates after it. Unsupported syntax can leave the derivation
incomplete. The installed driver, checker and signed claims are unchanged.
The [next milestone](f0029-family-update.md) covers production translation
of publish's `next`. The remaining bodies, the
[specialization-independence obligation](https://github.com/vrai-lang/vrai/issues/551)
and the other G4 production replacement gates remain open.
