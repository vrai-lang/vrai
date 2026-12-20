# SI-05 discovery from the original graph

[assess](SpecializationDiscoveryOutcome.lean) takes the parser graph,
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

## Production outcomes

`assess` meters the production checker before consulting the
[syntactic inventory](SpecializationDiscoveryInventory.lean).
[Metered execution](SpecializationDiscoverySource.lean) starts from the
entry returned by production's `Pure.read`, which can remove pure traits.
Discovery still requires the original entry to be unchanged. The theorem
`read_metered` proves both readers select the same source whenever the
discovery reader succeeds. Only an **accepted** inventory may supply
evidence to the experimental provider.
The theorem `assess_sound` covers all three outcomes.

* **Accepted** includes the measured execution. The production state is
  exactly the state returned by `Front.run`. [References](SpecializationDiscoveryReferences.lean)
  compares distinct source occurrences against all ordinary function
  resolutions immediately after checking callers. It also checks the ordered
  reference lists, including duplicates, by enclosing callable. Each path
  retains the selected method key through the final recording.
  [Queues](SpecializationDiscoveryQueues.lean) compares allocation order
  relative to the declared type count, type origins, completed slots,
  and the ordered queue and poll stamps. Stamps include the actual unit,
  owner, method key, method name and original binder substitution.
  [Readback](SpecializationDiscoveryReadback.lean) checks the installed
  signature, parameter names, selector tail and translation dependencies
  for every queued method, including missing conversions and the ordinary
  fallback table. The declaring unit can differ from the catalog slot.
* **Rejected** carries the complete production diagnostic. At the default
  budget `rejection_iff` holds in both directions for non-resource errors,
  even outside the inventory grammar. [Production phases](SpecializationDiscoveryPhases.lean)
  use `defineCallable`, `collect`, `lowerModel` and `firstError` directly.
  Failed callers roll back, later callers still run, and the checker
  sorts diagnostics after the first drain. Syntactic sites alone never
  establish a successful request.
* **Exhausted** identifies the first or second drain, a checker depth
  diagnostic or the traversal depth bound. `depthError` recognizes the
  checker's current resource messages. [Metering](SpecializationDiscoveryMeter.lean)
  observes each production poll, including the final empty one. Each
  drain gets `min budget checkDepth` polls. A short drain stops before
  selection of any diagnostics it would have returned. Completed drains
  are stable at larger budgets. At the production limit a short drain
  erases to the actual checker loop-limit error.

Outside the three outcomes, `Except.error` reports a missing scope or a
failed correspondence check. If `meteredSource` cannot establish a checker
start state, `unmetered_gap` gives `.outside .source` for every budget below
`checkDepth`. Only at or above that limit can the unrestricted checker
supply a fallback diagnostic. A mismatch in predicted work after a
completed run is an audit failure. It cannot produce a program rejection,
a budget result or evidence.

## Source and translation theorems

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
* [independence](SpecializationDiscoveryOutcome.lean) starts from
  `assess g name n = .ok (.accepted i r)`. For any selected hit it relates
  the original method's production translation to any projected order
  drawn from the inventory retaining that hit. [Relocation](SpecializationDiscoveryRelocation.lean)
  transports the body across unit numbers, including the conversion
  marker. Translation equality includes exact errors at common fuel.
  SI-05 then gives the same observations for another such order, again
  at a **common environment and enclosing model constructor**.

## Scope and reassessment

The entry may use ordinary imports and model inheritance. Generic owners
have one stored field of the first parameter type, one inherent impl
and one or more selector methods. The [selector rules](SpecializationGeneral.md)
apply to each reached tuple, including the optional second ground or
literal-range argument. The [traversal](SpecializationDiscoveryTraversal.lean)
covers positional calls, action probes, simple lets, guards, blocks,
explicit struct fields and complete conditionals without context-driven
arm reordering. It excludes nested generic calls in arguments because
production appends references after checking arguments. It also refuses
calls in operands whose order is left open,
receiver dispatch, generic model settings, unsupported declarations
and unrecognized forms. Model settings must be paths, Booleans or lists
of paths. Model validity is still checked by production.

This is a checked correspondence for each accepted execution. No caller
typing rules, recording assumptions or traversal-completeness hypotheses
are supplied. There is no proof that every production success inside a
syntactic fragment must pass reconciliation. The action probe count is a
source prediction. Production records the committed function reference
once and the allocation effect, without a separate event for each probe.
A claim about the full internal sequence would need another observation
point in the checker. The comparison with alternate schedules concerns a
selected body in the projected batch, without rechecking edited models.

## Reproduction

For an independent submission, follow the [frozen host protocol](SpecializationDiscoveryFreeze.md).
Give the author only the [source and submission guide](AuthorGuide.md).
The [first result and follow-up controls](SpecializationChallenge.md)
record costs and give a separate reproduction command for the controls.
The baseline below runs the existing fixtures.

From the repository root in a clean checkout, emit the guarded plan with
`just --justfile formal/experimental/independence/SpecializationDiscovery.just plan /private/tmp/si05-discovery-accept`.
Use a fresh absolute output directory. Save stdout outside that directory
and run it separately under Bash. The plan runs the previous SI-05 gate
and its three isolated controls, compiles the discovery audit, and feeds
only graphs and model names to the new driver. The reference comparison
runs afterwards. The qualified fixture tests two aliased imports in both
file orders, two same-named methods at different ordinals, an unused
caller and the invalid caller.

[Pending controls](SpecializationDiscoveryControls.lean) use parser exports
with Rust lowering results. Caller errors before the first call and
between two calls leave zero committed jobs. A later uncalled sibling
can still queue two jobs. A queued error earlier in the file wins over a
caller error collected first. The checks compare diagnostic file, span
and text and exercise budgets one poll short. Repeated requests share
one job, and two unused generic declarations leave both drains empty.

The pure-trait regression appends an unused trait to the queued-error
fixture. One poll runs the method, leaving no poll to observe the empty
queue. Two polls recover the production diagnostic at its original span.
The valid variant returns a source gap after two polls. A missing model
also exercises the fallback boundary at `checkDepth - 1` and `checkDepth`.
