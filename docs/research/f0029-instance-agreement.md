# G4 shared production checker experiment

The [G4 decision](../F0029-evidence-producing-elaboration.md) puts finite,
fixed and every-N safety on one migration path. For one fixed graph, the
size, names and spans come directly from the export. No numbered-label
generator or size substitution is needed. The proof consumer is the
experimental installed driver, via automatic finite certification and
explicit fixed induction on the same selection.

## What transfers from every-N

| Existing component at [59405c495](https://github.com/vrai-lang/vrai/commit/59405c49593d8d820f047655367b410ea31d5206) | Reuse on a single graph |
| --- | --- |
| FamilyReaders | `agree`, `Plain.checker`, `matches_iff` and `readFrame` connect direct selection, exact ordered occurrences, init, next and deadlock policy to the production readers. Retain the one-domain and freshness checks. |
| FamilyDefine | The existing type pass uses `define_types` for declaration edits and scope preservation. Reuse the actual labels, declaration IDs and field layout. |
| FamilyPasses | Its all-size statements depend on `ParametricInput`. [InstanceInput](../../formal/experimental/f0029/InstanceInput.lean) applies the underlying `type_passes` and `table_passes` lemmas once, then constructs the starting state and targets from that file. Cross-size identity and specialization independence remain separate. |
| FamilyLinks | Use `Targets`, `Resolved.reference` and the mutation controls on the final state. Every init, next and invariant path resolves at its own span to the source declaration, including both copies of a repeated predicate. |
| FamilySegments and the dispatcher | Reuse actor choice, calls, fresh recording sites, body visits, bounded recursion and `accept`. [InstanceBodies](../../formal/experimental/f0029/InstanceBodies.lean) adds two rules from the existing production `FragmentBlocks` proofs, integer record construction and a field compared with an integer literal. |

[InstanceSegments](../../formal/experimental/f0029/InstanceSegments.lean)
constructs evidence for every method in declaration order, including
methods absent from the selected request. The kernel checks the combined
site list, call graph and correspondence to the source method list.
[InstanceAgreement](../../formal/experimental/f0029/InstanceAgreement.lean)
proves that `Surface.Check.checkModelInfo graph selection true false`
returns success with the stated invariant names and deadlock policy,
and that the production translator reads the same entries and references
from the resulting state. Changing a resolution slot or dropping its
function definition breaks the link. Dropping the definition also
prevents a successful production `refFn` lookup.

[InstanceFinite](../../formal/experimental/f0029/InstanceFinite.lean) and
[InstanceFixed](../../formal/experimental/f0029/InstanceFixed.lean)
pair that result with `Finite.Certified` or `Induction.Result` at the
same `Machine.Checked` index. A changed failure reason, including an
altered occurrence, cannot pass on the certified trace. Only
`propext`, `Classical.choice` and `Quot.sound` occur in the joint proofs.

## Evidence

Direct guarded runs used the installation's exporter and verification
templates, pinned Lean, one thread and the 16 GiB limit. Times and peak
RSS below cover the `InstanceAgreement` invocation alone. Shared builds,
the two input and segment leaves and certification are separate.

| Selection | Finite proof | Fixed induction | Agreement seconds | Peak bytes |
| --- | --- | --- | ---: | ---: |
| [dial](../../formal/experimental/f0029/fixtures/dial.spock) · stable | Two states, duplicate `bounded`, default deadlock policy | Proved | 16.69 | 1,146,699,776 |
| dial · broken | Two-state replay, `low` at occurrence and slot 1, deadlock disabled | Open `InductionAdvance` | 16.87 | 1,149,009,920 |
| [reading](../../formal/experimental/f0029/fixtures/reading.spock) · routine | Two states, explicit deadlock check | Proved | 8.60 | 1,131,429,888 |

Reading changes the record and field names, values, bound, carrier,
declaration order and method count with no Lean edits. The broken
selection has a real counterexample from finite replay. Its open
induction proof alone makes no violation claim. In two separate negative
runs the finite verifier refused a candidate from the other selection
and failed verification after changing occurrence 1 to 0.

Use `experimental-instance-agreement` in `formal/experimental/f0029`
with an absolute installation path, a clean detached every-N checkout
at the revision above and a fresh absolute output directory. The recipe
checks six installed CLI results, reconstructs the packets and verifies
their receipts where present. It then builds the shared production
modules with `experimental-family-passes` and rechecks the actual finite
artifacts and fixed proof subjects alongside production acceptance.
The separate dependency leaves both lanes and the installation unchanged.
Installed end-to-end execution awaits the host. The sandbox denied the
nested runner access to the shared Lean slot. The direct kernel results
above carry no installed acceptance credit.

## Boundary

The examples use a single file, direct selectors, one nonempty atom
domain, one integer field, literal record returns, an actor dispatch
and field comparisons. There are no auxiliary invariant projections,
imports, generic specializations or constraint filters here. This is
one-way production acceptance for the checked examples. It establishes
neither checker equivalence on arbitrary input nor semantic equivalence
of the two lowerings. The installed proof format and strategy selection
are unchanged. All ten finite outcomes and corruption controls, SI-05,
full compatibility and human review remain graduation gates.
