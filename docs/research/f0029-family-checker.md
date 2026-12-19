# G4 every-N checker agreement, declaration and model passes

The experimental driver still relies on the production checker.
This step extends [selection agreement](f0029-family-agreement.md)
on the same three exported inputs. **Full checker acceptance remains open.**
The proof does not assume that `Check.run false` succeeds.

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
gave the following final template costs. These exclude installation.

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

## Remaining boundary

The actual checker runs `defineCallables` between declarations and
model lowering. Prove it produces no diagnostics and preserves the
root scope, selected entries and declaration tables required by
`resolve_all`. Then discharge pending work, error selection and
`markRecursion`, and transport the recorded lookups to the returned
checker state. Only that composition can establish acceptance for
the installed driver's every-N consumer. Body translation, the
[specialization-independence obligation](https://github.com/vrai-lang/vrai/issues/551)
and the other G4 production replacement gates remain open.
