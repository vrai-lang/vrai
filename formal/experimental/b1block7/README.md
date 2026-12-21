# F0029 scalar blocks and ordered local bindings

Block 7 of #602 starts at a94bcf2f3. [Receiver.compile](../b1block6/ScalarRecursive.lean)
now covers every receiver-mode scalar expression read successfully by
the frozen lexical and charge passes under the existing prefix, state
and budget assumptions. This is a supporting theorem for the experimental
certified search driver. CP3 updated the Block 6 compiler and its callers
on this branch. Its earlier coverage experiment is retained as a control.

## The statement at CP2

[Locals.blockStep](LocalList.lean) gives `ReadAt` for a scalar block at
arbitrary lexical depth n+1 and measurement depth m+1. It takes the
existing helper prefix and an expression induction hypothesis at n and
m for each direct initializer and the tail. This hypothesis is uniform
in the layout and lexical environment satisfying the same prefix. The
block keeps the supplied flat permission. No body-root membership,
hand-selected helper, emitted term or successful evaluation is an input.

As before, `ReadAt` consumes the original field correspondence, successful
lexical and charge readings and a related state. Given sufficient reader
depth and a destination other than Nat, it yields a visit and a
`Receiver.Result`. [ReadAt.emit](SharedRead.lean) uses deterministic
visit to keep one term across all related states and derive inference
from the actual evidence. The source type, support, safe hint and
evaluation relation hold under the existing bounds. Evaluation includes
arbitrary hidden stages.

## How the two routes work

* [LocalStep](LocalStep.lean) preserves the helper tables, receiver,
  aligned locals, source types, hints and evidence context on extension.
  The binder shadows the previous hint even if its initializer gives
  no hint. The initializer sees the old environment.
* [SharedRead](SharedRead.lean) inverts `Machine.shared` together with
  the two source passes. [SharedLet](SharedLet.lean) proves the nested
  single-let case with `Raw.Checked.bind`. The initializer is checked
  without a destination. The body uses the extended raw context.
  `Checked.unhinted` accounts for the natural-number tracking performed
  by raw evaluation. The shared case keeps the actual inline piece.
* [LocalRead](LocalRead.lean) inverts the successful `Lex.block` loop,
  retaining the exact use list and declaration spans. [LocalOrder](LocalOrder.lean)
  proves that the production `Machine.localBindings` loop returns the
  reads in source order despite its reversed accumulator.
* [LocalBody](LocalBody.lean) relates `SourceSem.blockWith` to the
  right fold of emitted bindings. The type proof tracks the left fold
  inside `tyOf`. A typed inhabitant suffices to compile the suffix if
  an earlier initializer always faults. Only the actual related value
  enters the execution proof. A reached fault stops both executions.
* [LocalList](LocalList.lean) uses the exact statement charges and tail
  charge from the enclosing block. One reader step and two source ticks
  pay for entering the block. The remaining reader depth and twice the
  maximum child expanded height suffice for every statement and the
  tail. List length adds no depth. These bounds are sufficient.

## Discriminating checks

The examples use development expressions in the existing implementation-first
nested program's caller scope. They reuse its original graph, helper pass
and frame. Inner declarations use distinct test spans. The following are
kernel checks.

| Check | Observation |
|---|---|
| Nested shared lets, including same-sort shadowing | Old coverage is false. Visit returns the inline occurrence, raw production succeeds and the result is 7. |
| Field and helper initializers | Both emit bindings. Their results are 8 and 6. |
| Rebinding an Int local to a literal | The previous Int hint disappears. Subtraction against the receiver still yields 1. |
| Later staged argument reads shadowed x or self.x | The local version yields 6 and the field version 5. Lookup distinguishes the outer binder, both inner binders and the field. |
| Unused checked overflow before four more bindings | The emitted list includes all five names. The source faults and the target errs. A conditional masks the overflow only when unselected. |
| Missing name after that overflow | Evaluation still faults first. Lexical resolution and the production reader reject the suffix. |
| Insufficient budget | Reader depth 3 fails and 4 succeeds. The charged height is 5. Source fuel 3 gives a construct gap for subtraction, 4 a fuel gap and 5 a value. The proved bound is 10. |

[LocalExamples](LocalExamples.lean) checks the inline producer and ordinary
route. [ListExamples](ListExamples.lean) uses one proof across the list
examples. At CP2 it supplied the smaller-depth hypothesis on
the direct children. At CP3 it switched to compiling the whole expression.
[ListControls](ListControls.lean) checks the ordered uses, malformed
suffix and short budgets.

## CP2 evidence at c709f8dca

[LocalAudit](LocalAudit.lean) walks ten roots. The generic block step
reaches both routes, 8,696 constants and 1,025 modules. The generic
roots exclude the old coverage predicates, shared slice conversion,
recursive theorem and fixture proofs as constant dependencies.
At CP2 the example audit required both the new step and the old
recursive proof for the children. All walks had zero forbidden constants and
imports. The only reported axioms were propext, Classical.choice and
Quot.sound.

The CP2 build reused 104 unchanged Block 6 modules after source
comparison. The fresh nested export matched the
previous graph. Guarded single-thread wall times include startup.

| Group | Lean lines | Seconds |
|---|---:|---:|
| Generic binding and block proofs | 617 | 3.03 |
| Development examples and controls | 218 | 9.30 |
| Dependency and axiom audit | 51 | 3.98 |

The eleven modules took 16.30 seconds in total, peak 1,034 MiB.
The separate Block 1 `inventory`, `scope` and `replay` groups rebuilt
15 modules against retained captures in 12.24 seconds. The four
same-row checks and the outer #608 condition are unchanged. The conflict
control still passes stock translated replay and fails guarded replay.
The OPS-96 freeze matched byte for byte.

## CP3 compiler freeze at e70e4905e

[Receiver.recursive](../b1block6/ScalarRecursive.lean) inducts on the
measurement depth. Lexical depth, expression, flat permission, layout
and local environment may change. A positional actual keeps its caller's
prefix. Each initializer sees its predecessors, and the final tail sees
all binders. `Locals.blockStep` instantiates the induction hypothesis at
the smaller depth, using the same helper table and the exact charges
of the initializer list and tail. This also handles empty blocks.

[ReadAt.conditional](../b1block6/ScalarBranch.lean) uses `ReadAt.shared`
for the inline path. For a select it derives `needsContext = false` for
the then expression from successful measurement after flat permission
is consumed. Nested empty blocks use this same argument. The extra
lexical node on the else side remains accounted for.

[ScalarEmission](ScalarEmission.lean) records the actual receiver visit,
inference with its evidence and a result uniform in related states.
The compiler takes `Prefix`, ordered field agreement, scalar lexical
and charge readings, one related seed, reader room and a destination
other than Nat. Its evaluation conclusion uses at least twice the
expanded charge and includes arbitrary hidden argument stages. There is
no child proof, coverage test, root membership or successful value in
the caller interface. A previous helper still needs `Leaf.Covered`.

## CP4 application after the freeze

The new [Meter export](blocks.spock) is a development example with the
implementation before the helper. [BlockExport](BlockExport.lean) supplies
the two range declarations and the covered helper, then applies the
unchanged `Batch.walk`. `Meter.call` projects the sole paired initializer.
For every method table it produces one term, successful `inferIn` for
Int, and correspondence for all matching receiver states, hidden stages,
target depths and call environments. The same `Receiver.compile` handles
the two pours, both subtraction expressions and predicate on each of
`die_hard` and `changed`, and the initializer and six writes on `nested`.
The three earlier exported graphs reproduced byte for byte.

[BlockChecks](BlockChecks.lean) fixes the following observations.

* The call covers bytes [233,540). The second actual covers [249,539).
  The nine uses match the scheduled reading with exact binder and token
  spans. The two local `level` declarations start at 275 and 381, the
  original field at 19. The predicate has a block as its right operand.
  Both whole expressions fail the historical `supported` test.
* The emitted second argument binds `level`, `saved`, `level` and `unused`
  in order under the hidden first argument. The initializer of `saved`
  is an inline piece. The conditional for `unused` is a select.
* With reserve 3, level 8 gives 5 and level 0 reaches checked overflow
  in the unused initializer. Source fault and target error are projected
  from the same term that gives 5. Reader depth 4 fails and 5 succeeds.
  Source fuel 5 gives a gap. The sufficient bound of 14 gives the two
  predicted observations. Call height and expanded height are 7 within
  an action root of height 11. The call itself is absent from the roots.
* The retained list controls reject a malformed suffix even after a
  reached fault and test hint loss under shadowing. The flat route checks
  still distinguish the hinted and unhinted inline and select paths.

[BlockAudit](BlockAudit.lean) requires the application to reach
`Receiver.compile`, `Receiver.recursive`, `Locals.blockStep`, ordered and
inline production, the argument proof and value inference. The compiler
and Meter application exclude the historical coverage module. Across
the three audits, 36 roots had zero forbidden constants and imports.
The compiler reached 9,595 constants and 1,025 modules. `Meter.call`
reached 10,274 constants and 1,411 modules. Only propext,
Classical.choice and Quot.sound appeared in the axiom reports.

## Reproduction and incremental cost

Use this directory's `graphs` with the pinned installation and a fresh
private output directory. Then use `base`, `lists` and `meter` in order
with the lane guard, Lean executable, read-only merged library and that
output. `base` now builds `bindings` before the recursive compiler. Use
`freeze` with the accepted OPS-96 root and the output to check both the
compiler freeze and the B0 evidence. The exporter digest was
`bd77e94a508a2be27cdb5da20a3243b6ba911bb716887b0af9ec70f54e0ac4e9`.
The Meter graph digest was
`6ac5ebc4ce3cd76a8fff8cb2ce8515741f19bde81a2148fa5529c0f0e05aec68`.

The measured run reused 91 prior modules, rebuilt the following 28
modules with the stock compiler through the lane guard and treated
warnings as errors. Times include process startup and exclude export.

| Group | Modules | Wall seconds |
|---|---:|---:|
| Emission interface, conditional and recursion | 3 | 1.37 |
| CP1 and CP2 binding proofs rebuilt | 7 | 2.94 |
| Prior export applications and traversal | 5 | 9.42 |
| Prior controls and historical coverage | 8 | 20.57 |
| Prior audits | 2 | 13.05 |
| Meter application, 66 Lean lines | 1 | 1.89 |
| Meter controls, 96 Lean lines | 1 | 2.92 |
| Meter audit, 39 Lean lines | 1 | 2.32 |

Total 54.46 seconds, peak 1,033 MiB. Separately, the 15 Block 1
`inventory`, `scope` and `replay` modules took 11.83 seconds on retained
captures. The separate Block 1 audit took 2.20 seconds for six clean
roots. All four checks on the same rows and the outer #608 condition
remain mandatory. The conflict still passes stock translated replay and
fails guarded replay. The OPS-96 freeze matched byte for byte.

## Remaining boundaries

* `Prefix` requires a ready full source load, a built helper prefix with
  aligned tables, and covered leaves. General helper bodies require a
  separate declaration induction.
* The receiver-free bridge is still open. [deriveShared](SharedRead.lean#L13)
  already supports both modes through [Flat.Derived.read](../b1block3/FlatLeaf.lean#L27).
  [Steps.cons](LocalOrder.lean#L15), [Body.code](LocalBody.lean#L19) and
  [Emitted.read](ScalarEmission.lean#L10) fix `recv=true`. For
  [free helpers](../f0029/ModelBlocks.lean#L222),
  [Machine.scopedValue](../f0029/ModelDeclarations.lean#L162-L171) runs
  `localBindings` and reads the return-hinted tail with `recv=false`.
  Generalizing those reads requires `Typed` and `InScope` evidence for
  parameters and locals without the packed `self` required by `Rel` and `Scope`.
* Schema, site extraction and charge placement are still supplied for
  these applications. The proof concerns pure scalar expressions.
  Action statements, disabled continuations and simultaneous record
  updates have separate production and semantic obligations.
* The scheduled reading crosses the original frame. The older
  `Named.check` still requires order-sensitive `accepts`, which is false
  on Meter. No installed invocation, receipt or admission change follows.
