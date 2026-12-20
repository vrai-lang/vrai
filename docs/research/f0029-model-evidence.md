# Generated initial states and predicates (#587)

This experimental extension to the [action proof](f0029-action-evidence.md)
targets the installed certification driver's parametric branch. At checkpoint
8 the consumer is the [model evidence gate](../../formal/experimental/f0029/model-evidence/justfile).
It uses the driver's graph export, selection and structural checker. Production
translator comparison stays under #549. No new receipt or safety claim is issued.

## What the kernel checks

* [ParametricInput](../../formal/experimental/f0029/ParametricInput.lean)
  reselects the supplied graph at every positive size. The full frame keeps
  closed requests, including repetitions and spans. For the inline resolver,
  indexing primary labels preserves their names. The two domain guards
  follow from nonemptiness and distinctness. The kernel must then verify
  equality to the original plan with the label list still symbolic.
  Label-dependent resolution that prevents this reduction remains unsupported.
  The pilot still requires one primary carrier, no assignments, fresh
  generated names and an exact anchor.
* [evidenceInitial](../../formal/experimental/f0029/model-evidence/FamilyStartEvidence.lean)
  uses `Checked.initial` to preserve the ordered list and fault flag together.
  Indexed equality retains duplicates. Nonemptiness is equivalent to existence
  of a source start, even when another arm faults.
  [initialReadyFromEvidence](../../formal/experimental/f0029/model-evidence/FamilyStartReady.lean)
  additionally proves a nonempty list with no fault for supported total
  constructors, tables and choices. Failure to synthesize this stronger
  proof says nothing about the existence of a fault.
* [evidencePredicates](../../formal/experimental/f0029/model-evidence/FamilyPredicateEvidence.lean)
  uses `Checked.observations` and `Checked.assumptions`. The generated check,
  when present, precedes all declared occurrences. Each occurrence maps back
  to the indexed original request and its lookup, with the generated prefix
  offset only on invariants. An absent slot differs from a present fault.
  Evaluation covers every state. Policy equality preserves both explicit
  and default deadlock settings. `receiptBoundary` proves that the existing
  `Exact` contract holds precisely when assumptions are absent.

The templates consume the graph and model name. No expected target terms
or family-specific proofs enter generation.

## Checkpoint 8 integration warning

Independent review accepted `bc388a9b3` on [#587](https://github.com/vrai-lang/vrai/issues/587).
The shared `ParametricInput.lean` changed at `b437df4ed` to support
assumptions. Its Git blob changed from `3b6d5d767` to `0b5bcae72`.
This invalidates two existing sets of pins. Both checks must continue
to reject mismatched inputs.

* The [#579 audit](f0029-action-evidence.md#blind-trial-freeze-checkpoints-1316)
  stays tied to the implementation frozen at `1099415a4`. The accepted
  report at `9930af741` uses the same original template. Keep its pins
  and single-trial record unchanged.
* The M8 production template maps need independent revalidation against
  the proposed integration head before updating pins or integrating this
  change. Rebuilding the tools alone does not establish that the revised
  template satisfies the production contract.

## Model assembly

[evidenceModel](../../formal/experimental/f0029/model-evidence/FamilyModelEvidence.lean)
takes a size and a proof of positivity. It identifies the output of
`produce` on the resized graph and the selected model name, including the
exact frame, carrier size and unchanged program. The model assembled from
the four emitters equals the resulting `Checked.model`, including its
evaluator configuration. The proof uses `evidenceInitial`, `evidenceStep`
and `evidencePredicates` from the same template for every input.

`ModelAgreement` gives a typed model, the ordered initial and successor
outcomes with their fault flags, and indexed predicate agreement.
`Checked.safe_iff` transports safety in both directions. Using this
equivalence to certify a request still requires a safety proof and the
driver's other obligations, including model loading. A false or faulting
assumption remains a failed global requirement.

`evidenceModelAnchor` specializes this proof to the original graph and
selection. The `cohort` recipe takes the same arguments as `checkpoint`
and applies one template to publish, bounded publish and tcommit in
separate directories. It checks the observed selection, size, predicate
counts, deadlock policy and successor counts and faults at each initial
occurrence. These observations do not enter the theorem.

## Checkpoint 8 observations

The `checkpoint` recipe in the model evidence directory takes the absolute
runner, module directory, surface exporter and a fresh private output path.
It runs leaves sequentially with a 14 GiB floor on both volumes. The
`readings` recipe checks observable anchor results after elaboration.

| Model | Ordered initial states / distinct | Initial fault | Predicate observations | Axiom reports |
| --- | --- | --- | --- | ---: |
| choices | 3 / 2 | no | Range check then low, high, low. The last two states repeat. | 11 |
| checks | 2 / 2 | no | Assumptions true, false, fault, true. The second state's second declared invariant faults. | 11 |
| mixed | 1 / 1 | yes | Both checks hold on the successful state. Default deadlock checking stays enabled. | 10 |

These are direct guarded leaf runs and a separate check of their captured
output. All 32 reports used only `propext`, `Classical.choice` and
`Quot.sound`. The unchanged tcommit `ParametricStep` also compiled with
the revised reader. Host acceptance and independent review are separate.

## Checkpoint 12 observations

At `4155f161c` all three original files passed the same seven leaves
including `initialReadyFromEvidence`, `evidenceModel` and
`evidenceModelAnchor`. Each had one fault-free initial state. All
successor lists below are fault-free. Bounded publish has one generated
range check before its one declared invariant. All three models have
zero assumption requests. The additional development inputs above also
passed both model theorems, including the nonempty assumption list.

| Model | Anchor size | Checks | Deadlock | Successors | Wall s | CPU s | Peak bytes |
| --- | ---: | ---: | --- | ---: | ---: | ---: | ---: |
| publish.workers | 2 | 1 | on | 2 | 7.886 | 7.571 | 1,090,748,416 |
| bounded_publish.workers | 2 | 2 | on | 2 | 7.758 | 7.370 | 1,113,718,784 |
| tcommit.three_rms | 3 | 1 | off | 6 | 10.823 | 10.321 | 1,175,486,464 |

These measurements sum sequential guarded Lean runs with fresh per-model
directories and cached project imports. Peak is the largest leaf. The 21
leaves produced 39 axiom reports using only the standard three. The
`cohort-readings` recipe passed on the captured output. Export, cached
dependency builds, installation and the coordinator's host gate are
outside these timings.

The [variation interface](f0029-model-variations.md) describes the inputs
for separate authorship. The same templates must handle each variation
without handwritten target terms, family-specific proofs or added hints.
