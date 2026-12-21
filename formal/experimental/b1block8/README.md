# F0029 free scalar declarations

Block 8 of #602 starts at 401d7df87. This CP2 result supports the experimental
certified search driver. The proof was frozen at 3577c2433 before exporting
the development example. It covers one declaration at its actual position
in the ordered helper pass.

## What the theorem takes and returns

[Free.compileAt](FreeDeclaration.lean) takes the following evidence.

* `Pass.Source g c h q xs`, `Within q.cost` and a ready source load for
  the original graph and model. The independent source context remains
  the full one, including later declarations.
* A split `xs = pre ++ a :: rest`, a derivation `Pass.Built base pre prior`,
  and `Leaf.Covered earlier.fn.body` for each entry in `pre`. Built records
  the successful production entries and clean starting layout. The empty
  prefix needs only a clean layout with no functions.

The source pass recovers the recorded signature, block reading, earlier
lexical signatures, charge table and height bound for `a`. There is no
coverage premise on `a` or `rest`. The conclusion fixes one term before
quantifying over arguments. It includes the successful equality for
`Machine.scopedValue prior false a.fn`, the exact formal hints and result
shape, and `Flat.Evidence` under any aligned parameter context.
`Compiled.infer` gives the corresponding `Machine.inferIn` success.

For every `Parameters` pair of source and target values and every ambient
target environment, binding the source parameters succeeds with absent
`self`. At any source fuel at least twice the body's expanded height,
`SourceSem.evalBlock` and the emitted term's `evalIn` are related at the
declared sort for all target depths and call environments. This allows
checked faults. A gap has no such derivation. This theorem begins with
related argument values and makes no assertion that a caller evaluates
all its actuals successfully.

## One expression induction

[Mode](../b1block5/ReceiverState.lean) selects the runtime and evidence
obligations. Methods retain a witness of the original receiver relation
and a packed receiver in scope. Free bodies have `Typed`, absent source
`self` and `InScope`. They require the lexical receiver flag to be off.
The target environment can still contain a caller's receiver. Hidden
staging and local extension preserve the mode. Calls read actuals in
caller mode. Field resolution in free mode contradicts the lexical guard.

[Free.body](FreeBody.lean) consumes the original block with
[Locals.ordered](../b1block7/LocalList.lean) and discharges every child
by [Receiver.recursive](../b1block6/ScalarRecursive.lean). The producer
runs `localBindings` with `expression = visit 256` and no receiver,
then reads the tail at the same depth with the declared return hint.
The returned list folds right into the term. Each initializer sees only
earlier locals. A typed witness builds static suffix evidence even if
the initializer faults. Execution uses the actual value or propagates
the fault. The source pays one tick from `evalBlock` to `blockWith`.
No enclosing expression block or retry via a recursive stub is needed.

## Checks

[Tally](tally.spock) puts the implementation before its helper.
[TallyExport](TallyExport.lean) applies the theorem to the original graph
and empty earlier prefix. It also checks the independent frame crossing.
[TallyControls](TallyControls.lean) checks the following observations.

* Four ordered bindings put the body outside `Leaf.Covered`. The eight
  lexical uses distinguish the formal, both shadows of `amount`, the
  nested copy and the saved value by span.
* With input 7 the first shadow is 8, the saved value is 16 and the
  second shadow is 3. The masked case returns 13. Reaching the unused
  initializer's overflow produces a source fault and target error.
  Both target observations follow from the same emitted term. Fuel 1
  gives a source gap.
* The altered export uses `self.amount` in the tail. The same body reads
  in a caller scope with a receiver. Its tail returns 4 with receiver
  field 7 and local 3. The free lexical pass, classification and production `scopedValue` all refuse it.

[FreeAudit](FreeAudit.lean) walks proof bodies and imports, checks required
dependencies and prints axioms. The recursive call case still depends
on the leaf proof for earlier helpers. Removing that dependency from
`Prefix`, `Linked` and the call proof, constructing the earlier prefix
inductively, and using a non-leaf helper in an actual call remain open.
The older `Named.check` requires order-sensitive `accepts`, which is false
on Tally. Action proofs, admission, installation and receipt policy are
unchanged.

## Reproduction

Use the Block 7 `graphs` recipe and this directory's `inputs` recipe with
the pinned installation and a fresh external output directory. Run
`base`, `proof` and `checks` with the guard, Lean executable, merged
library and that output directory. The recipes use the guarded
`b1feas` probe. Run `freeze` with the OPS-96 output root and the build
directory. For the separate replay controls use the Block 1 `inventory`,
`scope`, `replay` and `audit` recipes with its capture inputs.

## CP2 measurements

The clean build exported 72 graphs and checked 124 modules against the
merged library. Successful single-thread guard times totaled 170.40 s,
including startup per module, with a maximum individual peak of 1,036 MiB.
These are module rebuild costs, not installed verification timings.

| Group | Modules | Guard seconds |
|---|---:|---:|
| Existing expression, call and local rules updated for both modes | 21 | 8.81 |
| Shared declaration signature lemma in LeafDeclaration | 1 | 0.32 |
| FreeBody and FreeDeclaration | 2 | 0.64 |
| TallyExport and TallyControls | 2 | 4.52 |
| FreeAudit | 1 | 2.56 |

The generic declaration walk reached 9,629 constants and 1,027 modules.
The Tally application reached 10,088 constants and 1,411 modules.
All six new walks found zero forbidden dependencies. Each reported only
`propext`, `Classical.choice` and `Quot.sound`. The same build includes
the Block 7 receiver regressions. The separate replay run used retained
captures and checked 16 modules in 14.51 s, including six clean walks.
The four same-row checks and the outer #608 requirement remain mandatory.
The OPS-96 freeze matched byte for byte.
