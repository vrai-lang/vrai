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
or family-specific proofs enter generation. The existing driver pins include
`ParametricInput.lean`, so installed comparisons need tools from the same head.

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
