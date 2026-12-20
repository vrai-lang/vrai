# #579 · action generation from structural evidence

**Decision at checkpoint 4.** Continue on the evidence path. For the
selected family, the existing producer already constructs the action
and the proofs needed after cutover. It needs no expected action, proof
search tactic or recording tables. Keep the established production proof
as a separate comparison on publish. The experiment gives no reason to
generate a second derivation of every site lookup in that comparison.

## Dependency diagram

```mermaid
flowchart TD
  G[Exported graph and model name] --> D[DriverSelect and Machine.produce]
  D --> P[Resolved Program and Derivation.next]
  R[Raw.produce and Raw.Checked] --> L[Piece.raw]
  C[Lexical context] --> F[Piece.ref]
  L --> V[ValueIn]
  F --> V
  V --> P
  P --> B[Body.emit, Body.typed, Body.preserves]
  B --> M[Checked.model, Checked.typed, Checked.successors]
  D --> N[ParametricInput reindexes the checked plan]
  N --> A[FamilyActionEvidence.evidenceStep]
  M --> A
  G -. current checker .-> T[Check.St, recorded types and resolutions]
  T --> U[FamilyTranslated and production stepActOf]
  U --> E[FamilyAgreement.allOutcomes]
  B --> E
  E -. compatibility only .-> X[FamilyActionComparison.comparedStep]
  A --> X
```

The [standalone module](../../formal/experimental/f0029/FamilyActionEvidence.lean)
imports only `ParametricInput`. It fails elaboration if either
`Surface.Check.St` or `Pipeline.Surface.Tr.stepActOf` is in its environment.
It uses the same graph decoder and selection as the experimental driver.
For this pilot `evidenceAnchor` checks that the raw selection is unchanged,
the original graph is recovered at the positive anchor and no additional
inductive list has changed the request.

For every positive size, `evidenceStep` links four facts. Production of
structural evidence succeeds on the resized graph. The emitted action
equals the checked model's next action. It has the computed state type
under the receiver environment. Its evaluation on **every** input equals
the independent source interpreter's entire successor list and fault bit.
That includes malformed and invariant-violating inputs. The result uses
neither checker success nor an expected target as a premise.

## One action traced

The fresh export of `publish.spock`, selection `workers`, matched the
accepted two-worker export byte for byte. The following trace is from
inspecting `checked.proof.next`. No trace is supplied to the proof.

| Operation | Structural evidence and existing rule |
|---|---|
| Select the actor | [Body.over](../../formal/experimental/f0029/ModelEvidence.lean) with `ValueIn.primary` emits `oneOf` over the ordered atom domain for size n. |
| Bind the method argument | [invoke](../../formal/experimental/f0029/ModelResolve.lean) evaluates the actual in the caller via `Body.call` binding `#arg.w`, then binds the formal `w` with a second call. Both lower to `letAct`. |
| Check the guard | `Body.require` consumes `disj` of `eq` on `index (left self) w` and the Waiting tag, and `member w (right self)`. The guard result has Boolean shape. |
| Read leaves | [elaboratePiece](../../formal/experimental/f0029/ModelPiece.lean) resolves the receiver and atom locals as `Piece.ref`. Each nullary phase constructor wraps a raw Boolean payload in `inl` or `inr` and `brand`. `Piece.raw` carries `Raw.Checked`. [Production](../../formal/experimental/f0029/Production.lean) supplies source origin, scope and the producer/read correspondence. `Piece.typed` and `Piece.preserves` use those checked leaves and scalar lowering. |
| Update and return | `Body.give` consumes `join` of the updated map and the union of the old set with a singleton. [ValueIn.emit, typed and preserves](../../formal/experimental/f0029/ModelLower.lean) recurse over these children. The corresponding `Body` rules assemble the ordered action. |
| Lift to the family | [ModelMeaning](../../formal/experimental/f0029/ModelMeaning.lean) supplies model typing and exact successor semantics. [ParametricInput](../../formal/experimental/f0029/ParametricInput.lean) proves fresh labels, unchanged resolution, successful reindexing and the exact size. |

## Cutover accounting

Keep the source selector, layout and origin checks, lexical environments,
typed evidence, checked scalar lowering, independent evaluation, family
domain and anchor proofs. These supply the reusable result. The existing
checked integer and fuel settings, core types, value representation and
ordered fault semantics are part of its contract. The [#578 comparison
rules](f0029-family-evaluation.md) remain useful where two independently
produced actions need comparison. They are unnecessary for emission.

The following dependencies belong to the current publish comparison.
They can leave the generation path when recording is retired. The
corresponding source-level obligations for scope, identity, typing,
calls and effects still apply.

| Current dependency | What consumes it |
|---|---|
| `Check.run false`, `checkModelInfo`, selected model, pending work and recursion checks | [Routed](../../formal/experimental/f0029/FamilyRoute.lean) connects the returned checker state to behavior, state layout and the selected next declaration. |
| `monoDone`, `patTy`, `typed`, `tyAt`, `resAt`, `resClash`, `refs`, `stepped` | [Log](../../formal/experimental/f0029/FamilyBodies.lean) tracks body checking. [entriesAt](../../formal/experimental/f0029/FamilyLookups.lean) projects only type, resolution and pattern tables for span lookups, including the recorded model references. |
| Empty `monoTy`, `monoRes`, `monoPat`, `monoWant`, `wantAt` and `atomBases` | `Ordinary` and `ordinary_reads` justify unspecialized reads, no requested coercion and the ordinary atom domain. |
| `types`, `opaqueTys`, `fnDefs`, `callables`, `fxOps`, `derived`, empty `effects` | [TranslationState](../../formal/experimental/f0029/FamilyChoiceTr.lean) and [lookupAt](../../formal/experimental/f0029/FamilyUpdate.lean) recover layout and call targets, including the string-keyed tables. |
| Handwritten terms, lookup lemmas, guarded return and action assembly | `FamilyTestTr`, `FamilyCondition`, `FamilyValueTr`, `FamilyPublishStep` and `FamilyTranslated` establish the old translator result. Only [the comparison](../../formal/experimental/f0029/FamilyActionComparison.lean) uses this branch of the diagram. |

`comparedStep` links the actual successful `stepActOf` result to the
generated action through the shared source semantics. At the anchor,
`publishBindings` proves that the two syntax trees differ. Production
binds the argument once, while structural evidence binds it twice.
Demanding literal equality would reject a valid translation. The
compatibility proof still relies on the existing handwritten production
derivation. This gate does **not** generate that derivation for new inputs.

## Measurements and remaining work

Local sequential Lean 4.37.0 checks used the delivery wrapper, one thread,
cached modules and fresh exports. The two standalone runs compiled
`InductionSelect`, `ParametricInput` and the identical action module.
Times are wrapper wall seconds. Peak is the largest individual process in
decimal MB. Export time and installation are excluded.

| Check | Seconds | Peak MB |
|---|---:|---:|
| Publish, accepted #578 comparison baseline on cached translation | 2.72 | 1,126 |
| Publish, standalone evidence including selection and reindexing | 3.40 | 1,071 |
| Of which the action module | 1.01 | 1,031 |
| Bounded publish, standalone evidence including selection and reindexing | 2.84 | 1,096 |
| Of which the identical action module | 0.77 | 1,033 |
| Publish, additional compatibility theorems on cached #578 results | 1.12 | 1,072 |

The baseline and compatibility measurements reused the #578 aggregate
translation with a scratch import alias. They exclude the cost of
producing that translation. All six new axiom reports used only
`propext`, `Classical.choice` and `Quot.sound`. Adding the production
translator import to a scratch copy failed at the dependency check on
`Surface.Check.St`. The separate-module host gates are
`experimental-action-evidence` and `experimental-family-passes`.

Handwritten inputs to the standalone path are the source and selection.
The shared proof has no field names, binder names, guard, update,
expected target, family-specific lemma or production table. It retains
the existing positive canonical-label family restrictions and requires
a supported closed request. The fixed host layout, method interface
and lexical grammar for the blind trial are explicit in the
[author sheet](f0029-action-grammar.md). Give the author only that sheet.

## Checkpoint 12 reassessment

**Continue with structural evidence for the blind trial.** On
[withdraw](../../formal/experimental/f0029/fixtures/withdraw.action) the
standalone path needed zero handwritten typed terms and zero new proof
obligations per action. The three Lean inputs are byte-identical to
checkpoint 4. This covers the entire worker choice, call, guard, map
write, unchanged set and record return at every positive size. The
existing producer and preservation lemmas do the work without a tactic.

| Boundary | Handwritten information remaining |
|---|---|
| Independent author | One UTF-8 declaration under the frozen grammar. The coordinator supplies its SHA-256 over the exact bytes. The existing `ModelResolve.visit` budget is 256 per expression, consumed recursively. |
| Fixed trial harness | The worker and phase types, record layout, all-Waiting initializer, two-worker anchor, `workers` selection, call from `next`, `recorded` invariant and default deadlock policy come from `fixtures/publish.spock`. The harness replaces the method and dispatch name. It checks the interface and export. Grammar membership and novelty are reviewed separately. |
| Checked generation | `DriverSelect` as `InductionSelect`, `ParametricInput` and `FamilyActionEvidence` use the selected graph. No action-specific hint, branch, lookup table, proof edit or target term enters this path. |
| Development observations | [FamilyWithdrawControls](../../formal/experimental/f0029/FamilyWithdrawControls.lean) supplies concrete inputs and expected outcomes only after generation. It is absent from the blind recipe. |
| Current recording translator | The separate publish comparison still requires the handwritten checker facts and production term described above. There is **no** new `stepActOf` success theorem for withdraw or an arbitrary declaration. The durable comparison is with the structural source interpreter. |

At `b4775db52` a fresh local sequential run with the same wrapper and
cached modules took 2.75 s for the three generation modules (1,070 MB
peak), including 0.80 s for the action theorem. The development controls
added 1.59 s (1,073 MB peak). All ten axiom reports used only the
standard three. These figures exclude export and host installation.
The initial state really deadlocks. Enabled inputs distinguish order
and exercise an invariant violation. A partial map produces a successor
and a fault together. The semantic clause rejects guard removal, reversal,
duplication and a size change that preserves that successor but loses the
fault. Generating this action establishes no safety certificate.

The recipes live in `formal/experimental/f0029`. The seven
`experimental-action-trial-test` tests use the real exporter. The host
development regression is `experimental-action-withdraw`. The separate
`experimental-action-trial` recipe takes the lane runner, module directory,
exporter, declaration path, committed digest and unused absolute output
path in that order. It creates a fresh directory, captures the combined
log and exit status, and refuses reuse. After export, `input/input.json`
identifies the declaration, assembled source, graph, selection and three
Lean inputs. The harness checks a second export byte for byte. These
checks are operational evidence outside the Lean theorem.

Seal the digest before checkpoint 17 and freeze the implementation,
lemmas and invocation template before reveal. Preserve the first result.
A repair after reveal counts as a miss and requires a new holdout.
Independent full-family certification through the installed driver (#576),
the Rust evidence bridge and signed claims remain separate.
