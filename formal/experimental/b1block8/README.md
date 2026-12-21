# F0029 free scalar declarations

Block 8 of #602 supports the experimental certified search driver.
The ordered free helper pass now works without a leaf-body premise.
The generic proof at 89bfbf410 predates the Gauge development export.
The earlier single-declaration proof at 3577c2433 predates Tally.

## Ordered pass

[Free.finish](FreePass.lean) takes `Formed`, `Within`, a ready independent
source load for the original graph and model, and a clean base layout
with an empty function table. It yields the actual source entries,
`Pass.Finished`, and semantic evidence for every cut. The production
[first pass](../f0029/ModelBlocks.lean#L212) completes without pending
declarations. The rounds and final reorder agree with that same layout.
The associated-function pass at line 222 is separate.

* [Free.Compiled](FreeContract.lean) fixes the output of
  `Machine.scopedValue prior false`, its evidence and its run theorem.
  `Free.All` associates that contract with each split of the original
  list and each production derivation for the preceding prefix.
  `Pass.Built` by itself establishes no evaluation correspondence.
* [Free.entries](FreePass.lean) inducts on the number of declarations
  before the current one. The step [Free.compileAt](FreeDeclaration.lean)
  receives semantic evidence only for those earlier entries. It retains
  the full source frame. `Free.All.compile` projects `Pass.Compile` for
  [Pass.finish](../b1block4/PassProduction.lean).
* [Prefix.select](../b1block6/ScalarPrefix.lean) derives the same code
  from a lexical call, the reversed charge table and a successful
  lookup in the producer's functions. [callAt](../b1block5/ReceiverCall.lean)
  uses that code's evidence and run theorem directly. The recursive
  compiler imports the contract and has no dependency on the proof
  of `Free.compileAt`. [Free.invoke](FreePass.lean) exposes the selected
  declaration, `applyFn`, `visit`, inference and uniform evaluation.
  Actuals descend on syntax with the caller's whole prefix.
  Only the callee body uses a shorter prefix.

## Individual declaration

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

## Frozen application and controls

[Gauge](gauge.spock) places the implementation first. The free source
order is `early`, `in_band`, `later`, `copy`.
[Gauge.call](GaugeExport.lean) projects the single predicate from the
real frame, derives its budget from the method root and applies
`Free.invoke` once. All matching states, hidden staging, target depths
and call environments share a term. There is no hand-built derivation
for the nested actuals or helper bodies.

* [GaugeControls](GaugeControls.lean) pins use and declaration spans.
  The first initializer sees its formal and the next sees the shadow.
  For input 7, `early(later(copy(7)))` gives 16. Reversing the arithmetic
  functions gives 12. The predicate holds at 7 and fails at 8.
  Reaching overflow in the unused second actual faults. The masked
  branch succeeds. Insufficient fuel gives a gap and reader exhaustion
  gives no term.
* [GaugePrefix](GaugePrefix.lean) identifies the earlier table as
  exactly `[early]` for the free body. Its emitted code is the one
  found at the call after reorder. The body runs with absent source
  `self` even when the ambient target contains a receiver. Keeping
  `in_band` visible but dropping the two later declarations breaks
  both lexical resolution and production of the caller.
* [GaugeCross](GaugeCross.lean) substitutes source and compiled bodies
  with the same signature and charge, preserving the key. The two
  compiled bodies give 14 and 5 at 7. The substitution violates
  `Pass.Listed`. A separate substitution uses the cheaper charge of
  `copy` while preserving the code. It fails the table equality.

[GaugeAudit](GaugeAudit.lean) and [FreeAudit](FreeAudit.lean) walk types,
definitions, proofs and imports. The positive paths exclude
`Leaf.Covered`, `Leaf.Valid.compile` and the legacy leaf worklist.
The historical first-argument comparison in Block 5 retains its
separate leaf proof. The original and permuted Die Hard applications,
Meter, Tally and the nested examples now derive the prefix with no
per-helper proof.

## Boundary

A method application still supplies the graph and invocation, formation
and budget, successful source load, agreement, initial clean layout,
ordered field schema and static site readings. For Gauge the export
discharges these on the original syntax, including the root charge
and the predicate projection. The general expression theorem uses
aligned environments, lexical and measured readings, room, and a safe
hint. These results do not prove the entire method or any action.
The older order-sensitive `Named.check` requires `accepts`, which is
false for Gauge and Tally. Installation, policy and trust are unchanged.

## Reproduction

With a new external output directory, run Block 7's `graphs` and this
directory's `inputs` and `gauge-input` recipes using the pinned installation.
Run `base` and `checks` with the guard, Lean executable, read-only merged
library and that directory. The Block 6 recursive recipe runs the
`proof` subrecipe between expression compilation and the applications.
Run `freeze` with the OPS-96 output root and the build directory. For
the separate replay checks use the Block 1 `inventory`, `scope`, `replay`
and `audit` recipes with its capture inputs.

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

## CP4 measurements

A clean guarded build of 131 modules over 73 exported graphs took
186.46 s summed across processes. The largest individual peak was
1,037 MiB. All sources matched the checkout and none of those module
names was present in the read-only merged library. These times include
startup on each invocation.

| Incremental rebuild group | Modules | Guard seconds |
|---|---:|---:|
| Changed reusable rules and traversal | 8 | 2.68 |
| Gauge export and application | 1 | 2.50 |
| Gauge controls and free-body projection | 3 | 6.00 |
| Gauge dependency and axiom audit | 1 | 5.40 |

The first row covers FreeContract, ReceiverCall, ReceiverLookup,
ReceiverMethod, ScalarPrefix, FreeDeclaration, FreePass and ExportWalk.
It measures those changed modules with dependencies built. The complete
build includes the prior applications and audits.

| Root | Constants | Imports |
|---|---:|---:|
| Receiver.callAt | 7,124 | 1,009 |
| Receiver.recursive | 9,525 | 1,026 |
| Free.finish | 9,677 | 1,029 |
| Gauge.call | 10,269 | 1,415 |
| Gauge.isolation | 10,284 | 1,417 |

All 187 dependency walks (186 distinct roots) found zero forbidden
constants and imports. The 188 axiom reports used only subsets of
`propext`, `Classical.choice` and `Quot.sound`. The separate 16-module
replay build used retained captures and took 14.78 s. The four same-row
checks, #608 and the OPS-96 freeze were unchanged. No installed timing
or acceptance claim follows from these measurements.
