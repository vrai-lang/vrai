# SI-05 discovery from the original graph

[Discovery](SpecializationDiscoveryInventory.lean) takes the parser graph,
the selected model name and a pending-round budget (default `checkDepth`).
The intended consumer is the experimental F0029 evidence provider. This
gate does not change the installed certification driver.

## Boundary with #580

Pass the original graph and the invocation's model name to both readers.
[Extracted.selected](SpecializationDiscoveryProjection.lean) retains the
unique written `ModelItem` selected by `F0029.Frame.named`, along with the
production `resolveModel` result and units. The written selection is the
same filter as `Scope.modelsNamed` at 4234317ed. #580 owns invocation
options, bindings, generated checks, invariants, assumptions, other settings
and their source order. #551 owns generic calls, including uncalled bodies,
and their resolved allocation identity. Keep the two orders separate.
A classifier refusal still applies to the entire input. The two branches
have separate gates.

## What is proved

* [reader](SpecializationDiscoverySource.lean) factors the real
  `checkModelInfo` continuation, including failure.
  [split_run](SpecializationDiscoveryDeclarations.lean) separates
  production declaration passes from the remaining checker.
* [occurrence_origin](SpecializationDiscoveryOccurrence.lean) connects
  each resolved identity to `qualify` and `ty` in the caller's declaring
  state. The site retains the original path, arguments and spans.
  The projected batch has one slot per generic owner. Its local caller
  slot is the owner slot, since the admitted type arguments have no
  caller-local names. A slot is neither a graph file index nor a
  production type allocation.
* `Extracted.each` preserves every traversal occurrence in order.
  `Extracted.planned` and `probes` show how repeated action probes and
  repeated calls share one allocation per resolved tuple and one job per
  method. The projected first drain needs one round per job and a final
  poll. The second reserves an empty poll. The budget applies to each
  drain separately and is capped at `checkDepth`. `Extracted.exhausted`
  rejects a smaller budget without truncating the inventory.
* [Extracted.evidence](SpecializationDiscoveryEvidence.lean) links each
  emitted scalar result to the original implementation, member, written
  argument, type and source evaluation relation. An inapplicable shape
  and an applicable provider refusal have different replies.
* [Extracted.project](SpecializationDiscoveryProjection.lean) applies
  SI-05 to any two catalog schedules over the discovered occurrences that
  retain the target. It compares the selected body at common translation
  fuel, in the **same environment and enclosing model constructor**.
  The observations include values, faults, empty successor lists and
  verdicts. It makes no claim about edits to the enclosing model.

## Scope and remaining production obligation

The entry may use ordinary imports and model inheritance. Generic owners
have one stored field of the first parameter type, one inherent impl
and one or more selector methods. The [selector rules](SpecializationGeneral.md)
apply to each reached tuple, including the optional second ground or
literal-range argument. The [traversal](SpecializationDiscoveryTraversal.lean)
covers positional calls, action probes, simple lets, guards, blocks,
explicit struct fields and complete conditionals without context-driven
arm reordering. It refuses calls in operands whose order is left open,
receiver dispatch, generic model settings, unsupported declarations
and unrecognized forms. Model settings must be paths, Booleans or lists
of paths. Model validity is still checked by production.

The source inventory describes syntactic sites. It cannot by itself
establish that a caller reaches them. The `invalidCaller` regression has
three sites and a type error before the first call in its initializer.
Rust and the recording checker reject that model. A production agreement
theorem must preserve the actual diagnostic on rejection. On completed
runs it still needs to connect traversal to the concrete body checks,
pending queue, both drains and the recorded reads of the original methods.
Allocation order, caller resolution and provider results on parser exports
are executable checks at this checkpoint.

## Reproduction

From the repository root in a clean checkout, emit the guarded plan with
`just --justfile formal/experimental/independence/SpecializationDiscovery.just plan /private/tmp/si05-discovery-accept`.
Use a fresh absolute output directory. Save stdout outside that directory
and run it separately under Bash. The plan runs the previous SI-05 gate
and its three isolated controls, compiles the discovery audit, and feeds
only graphs and model names to the new driver. The reference comparison
runs afterwards. The qualified fixture tests two aliased imports in both
file orders, two same-named methods at different ordinals, an unused
caller and the invalid caller.
