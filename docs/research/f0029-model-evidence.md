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

## Checkpoint 13 freeze

Checkpoint 12 received independent review at `236231c69e37d55ab6c010046d1ec03b386dae7d`
(tree `85c77aa4206f1ad0ebedbb8d71de5382bef73c7c`). Freeze its implementation,
variation sheet and gate unchanged. The [trial recipe](../../formal/experimental/f0029/model-evidence/freeze/justfile)
and [pin manifest](../../formal/experimental/f0029/model-evidence/freeze/pins.json)
belong to #587 alone. The coordinator seals the three original file digests
on #587 before disclosure.

| Local input | SHA-256 |
| --- | --- |
| Author sheet | `78ecf0ee80baa2d5d9678625a16033c526f42c45def39932dd5eab946675d2c8` |
| Seven implementation leaves | `71646336c8a3106c9860f620ab7830f1cbd06663aedcbe7d66e5e83cfc6444c4` |
| 100 imported project sources | `3fbaa72da40f58dc142a143736be8567e81c6cd83400a6fb10bfb527dc2d3b88` |
| 100 cached project objects | `252b770ee7e68fdc0970a1b7979e57419cfd1cc131410ab22dc41cdf7da7e7b0` |
| All 107 project sources | `82052a643947a807664ff7ef2592e6e9992340b2b77865365618e354f929f973` |
| Trial justfile | `a5359e4e41d1aae51ae0064108a906eed69a6df864824878d5a362d8b8d3adf9` |
| Gate justfile | `fc393c23f29c0c2ec72de0589f09bbd341ffd2f5a6dbf99a5b4549a0ab115ef4` |
| Complete pin manifest | `53eef5e178b90e2a4af8b31aae981726dda8b9497abb96cd8e8214efa9327bea` |

Group hashes use the #579 convention. Sort by dotted module name, then
hash the concatenated UTF-8 lines containing the lowercase file SHA-256,
two spaces, module name and LF. The manifest also pins the individual
leaves, export recipe, exporter, toolchain file, Lean, runner, guard,
Python, just, audit probe, audit recipe and observed import order.
These are local byte identities. They do not attest cache provenance.

The graph-free `audit` uses the existing probe for the same three external
roots, `DriverInput`, `Pipeline.SymEval` and `ParametricGenerator`. It observed
100 distinct project imports and four standard-only axiom reports.
`verify` matched the manifest. `test-audit` rejected a reordered copy of
the inventory on its digest alone. No model input entered these checks.

### Invocation and first result

Use the `trial` sequence once per sealed file. Arguments in order are the
absolute runner, module directory, exporter, graph-free audit directory,
absolute source path, sealed SHA-256, selection, fresh private output path
and mode. Use `ready` for the total-initialization cases and `preserve`
for a designated partial initializer. A predicate fault alone does not
change the mode. Fix the mode before execution and never retry in another.

Run `preflight` before export. Verify the sealed bytes and all pins,
then use the unchanged `check` sequence. Run `input` once on the original
source and selection. In order compile `InductionSelect`, `ParametricInput`,
`FamilyActionEvidence`, `FamilyStartEvidence`, `FamilyPredicateEvidence`
and `FamilyModelEvidence`. Append `FamilyStartReady` only for `ready`.
The local lane runs the wrapper directly from each recipe-selected source
directory because nested lock acquisition is blocked. Use the output
directory first on the module path, one thread, 16,384 MiB, warnings as
errors and the exact output paths from `check`. Check the 14 GiB floor
on both volumes before every leaf. Run sequentially with #585 priority.

Preserve the first log, status and available artifacts for each file.
Stop that file at its first failed stage. Report refusals, proof failures
and infrastructure stops separately. Do not edit or reformat the sources,
add hints or change the frozen proof after disclosure. Keep any later
corruption controls separate from the original trial outputs.

## Checkpoints 14 to 16

The [three independent files](https://github.com/vrai-lang/vrai/issues/587#issuecomment-7884339248)
matched their seals. The complete manifest verified at
`c1aa9f2e69ae94b18f488353421ca0819dc68594`.
Each first and only trial proved `evidenceModel` for every positive size
and `evidenceModelAnchor` for the original graph. Alpha and beta also
proved fault-free nonemptiness. Gamma had an initializer arm that overflows
and used the predeclared preservation-only path. There were no refusals,
retries, handwritten target terms, hints or family-specific proof edits.

| File | Mode | Initial occurrences / distinct | Assumption | Wall s | CPU s | Peak bytes | Axiom reports |
| --- | --- | ---: | --- | ---: | ---: | ---: | ---: |
| v1 alpha | ready | 2 / 2 | true | 7.578 | 7.029 | 1,090,060,288 | 13 |
| v2 beta | ready | 3 / 2 | false | 7.597 | 7.141 | 1,087,029,248 | 13 |
| v3 gamma | preserve | 1 / 1 plus a fault | fault | 6.662 | 6.221 | 1,088,733,184 | 12 |

The counts and assumption readings are anchor observations. Alpha retained
the first declared invariant twice, separated by another request. Beta
retained the first state again after the second state. Gamma kept the
successful result alongside the arithmetic fault. A false or faulting
premise precludes safety even when preservation succeeds. These results
do not establish production translation or an installed safety certificate.

Wall and CPU times sum guarded Lean leaves. Peak is the largest per-leaf
RSS. The first-result summary SHA-256 is
`e77e3ab575dcfaf8a2611d52206ff4978f5368a801c56d7c3d2d542bc017ac79`.
All 128 entries in the preserved artifact inventory still verified after
the controls. Its SHA-256 is
`e6deaab229cd85164fb9fcb2fd7c2cb0dc180af83554e9ef8361e7baba56344f`.

### Rejection controls

The [control gate](../../formal/experimental/f0029/model-evidence/controls/justfile)
requires the pinned local toolchain, cache, graph-free audit and preserved
first-result directory. It validates the freeze, checks the inventory hash
and copies six authenticated Lean objects per file into new directories.
Only the [shared controls](../../formal/experimental/f0029/model-evidence/controls/ModelCorruptions.lean)
compile there. These checks use the sealed anchors and their common
boolean, integer and map record layout. They do not rerun the blind trial.

Each of 17 mutations per file contradicts an observation required by
`ModelAgreement`. The proofs use the semantic fields, without invoking
the model identity field.

* Three initialization changes. Remove the last arm, exchange results
  or duplicate the sole successful result, and block initialization.
  Removing beta's last arm preserves the set. Removing gamma's last arm
  preserves the entire returned list and loses only the fault.
* Three changes to the generated bound. Omit, duplicate or exchange it
  with the first request. A negative integer distinguishes the two slots.
* Five declared predicate changes. Drop, duplicate, reorder or redirect
  occurrences, or turn an evaluation fault on malformed input into false.
  Equal-length changes are checked on distinguishing values.
* Three assumption changes. Remove, duplicate or replace the one closed
  occurrence. Replacement distinguishes false from true and a fault from
  false. The earlier development fixture covers multiple closed occurrences.
* Two step changes and one policy change. Duplicate the single stutter,
  block it or invert deadlock checking.

At `6c9f43c01` the three direct guarded control runs rejected all 51
mutations. Their wall times were 3.381, 3.618 and 3.407 seconds respectively,
with maximum RSS 1,078,198,272 bytes. The 38 trial and 24 control axiom
reports contained only `propext`, `Classical.choice` and `Quot.sound`.
The freeze still verifies. Independent M8 pin revalidation remains required
before integration, and the separate #579 freeze remains unchanged.
