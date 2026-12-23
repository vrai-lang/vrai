# RFC: Check model `inductive` entries outside signed B0

**Proposed for [#557](https://github.com/vrai-lang/vrai/issues/557).**
Keep the shared loader frozen. After review, add a proof-only reader under
`formal/experimental/f0/` that imports the existing semantics. Keep the
dependency one-way. No change to admission, the certification driver or issuance.

## What the annotation means

In [stock_ledger.spock](../../spock/examples/stock_ledger.spock#L32-L41),
`conservation` and `nonnegative` together propose a predicate I. The requested
properties remain `conservation` and `within_stock`. A candidate contributes
no assumption, transition guard, constraint, runtime check or failure slot.

For a validated annotation on model m in graph G, let E remove only that entry
from m, retaining every other node and span. Keep G as the source identity
and retain the original entry positions for diagnostics. Use the existing
loader on E. Changing only the candidate must preserve the starts, enabled
actions, simultaneous successors, faults, ordered requests and deadlock check
of E. Thus reachable states and safety are exactly those of E. Compare
operational results, allowing for shifted entry indices after deletion.

**Compatibility.** With no annotation on m, return G itself and delegate
directly to the old loader, including all stops, gaps and diagnostics. Require
identical load results and equivalent safety for every such input, including
every previously admitted model. Never inspect unrelated models for candidates.

This distinction matters today. [SemFrame.lean:84–92](../../formal/experimental/semantics/SemFrame.lean#L84-L92)
rejects the key. [SourceSem.Safe](../../formal/experimental/semantics/SemSystem.lean#L294-L305)
is false on a load gap. [CP2](../../formal/experimental/f0/stock/StockInput.lean#L9-L28)
proves that exact gap on G and a ready load on E. No proof on E can issue
safety for G under the current definition. A future shared loader would need
to prove that its safety on valid annotated G agrees with existing safety on E.

## Fail closed

1. Select the model uniquely under existing rules. For an annotated model,
   scan all entries before lookup. Require exactly one `inductive` setting
   with a nonempty sequence of two-component `StateType::method` paths.
   Reject repeated keys, empty lists, sets, calls and other expressions.
   Preserve order. Never silently discard a key or retry without metadata.
2. Resolve each path uniquely against the concrete state owner shared by
   init and next. Require a pure, nongeneric `fn(self) -> Bool` with no
   extra arguments. Reject unknown or ambiguous owners or methods, wrong
   signatures, actions and repeated resolved identities. A predicate may
   also occur in `invariants`. Report the offending entry or element span.
3. Check each body against the supported expression fragment. Propagate
   all ordinary loader failures. Unsupported bodies, inheritance and exhausted
   budgets yield no verdict. Invalid metadata is a validation error. Neither
   outcome establishes a model violation.
4. Prove every start satisfies I. For every well-formed state satisfying I,
   prove checked evaluation and preservation for every enabled successor,
   including absence of step faults even when another arm succeeds. Prove
   candidate definedness at starts and successors, and definedness and truth
   of every requested predicate under I. Discharge any enabled deadlock
   obligation or refuse the model. A missing proof stays unresolved. Only
   separate checked replay can establish a reachable failure.

## [#577](https://github.com/vrai-lang/vrai/issues/577) and D1

The [signed baseline](../../formal/experimental/b0dep/b0-v1-source/README.md)
covers Pillar 1 candidate `fbe4a8f26`. In both `b0_safe.inventory` and
`b0_bad.inventory`, line 14756 records the `Run.verified` import of
`SemFrame`. Lines 22264, 22423 and 22506 pin `entriesRead`, `keys` and
`readFrame`. An unchanged printed theorem or axiom list cannot establish
that these definitions stayed fixed.

**Shared edit.** Admitting the key in those definitions changes pinned
dependencies. Merely adding it to `keys` would silently accept unchecked
metadata. Before any shared change, obtain approval for a new audit candidate.
Rebuild both closure and violation packets and their dependencies from the
candidate. Review packet and object hashes, imports, raw and alias-expanded
fingerprints, statement digests, diagnostics and all inventory differences
across the nine roots and seven shared pins. Require fresh human #577 review
and sign-off before replacing any affected baseline. Replaying old objects
cannot validate new source. `Run.verified` remains mandatory for issuance.

**Isolated reader (recommended).** No signed root may import the reader,
even indirectly. Require unchanged signed inputs and byte-identical inventories
for both packets. Use the [D1 recipes](../../formal/experimental/b0dep/b0-v1-source/justfile)
`unit` and `audit` with D1 `e14e88923`, Lean 4.37.0 and the retained packets.
The comparison never refreshes the baseline. Separately verify the candidate
import graph and signed sources have not changed. Any drift or proposed
integration into the signed closure reopens review. This path buys checked
obligations only. It grants no new B0 coverage.

## Smallest implementation after approval

1. Add `SemFrameInductive` in F0. Return the validated ordered references,
   original sites and E together. Prove identity without metadata and the
   single-entry deletion property. Test every rejection above, including a
   valid first entry followed by an invalid duplicate.
2. Replace the CP2 diagnostic extraction in the pilot with this reader.
   Start with the existing two-field fragment, fixed stock 2, checked integer
   sum equality and lower bounds. Check the resolved bodies against I for
   arbitrary rows. Reuse the symbolic step bridge and eight obligations.
3. Run the [stock-ledger recipe](../../formal/experimental/f0/justfile)
   with the original gap control, invalid assumption, overflow replay and
   insufficient strengthening. Require standard axioms only and the isolation
   checks above. Stop before original-graph issuance, inheritance or overrides.

The decision requested is permission to implement the isolated experiment.
Any shared semantic change needs a separate decision.
