# F0029 scalar blocks and ordered local bindings

Block 7 of #602 starts at a94bcf2f3. The CP2 result is an induction
step for the experimental scalar compiler used in work towards the
certified search driver. All changes are confined to this directory.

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
examples. It discharges the smaller-depth hypothesis with Block 6's
compiler and a coverage test on the direct children only.
[ListControls](ListControls.lean) checks the ordered uses, malformed
suffix and short budgets.

## Evidence and boundary

[LocalAudit](LocalAudit.lean) walks ten roots. The generic block step
reaches both routes, 8,696 constants and 1,025 modules. The generic
roots exclude the old coverage predicates, shared slice conversion,
recursive theorem and fixture proofs as constant dependencies.
The example audit requires both the new step and the old recursive
proof for the children. All walks had zero forbidden constants and
imports. The only reported axioms were propext, Classical.choice and
Quot.sound.

For a fresh build, use this directory's `graphs`, `base`, `step` and
`lists` recipes in order. Use the pinned installation for the graphs,
then the lane guard, Lean executable, read-only library and private
output directory for the builds. Run `freeze` with the accepted OPS-96
root and the output. The measured build reused the unchanged 104 Block 6
modules after source comparison. The fresh nested export matched the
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

The block step has yet to be wired into the recursive compiler.
`Receiver.compile` still takes coverage and `Prefix` still requires
`Leaf.Covered` for helper bodies. General helper bodies, actions,
records, the order-sensitive `Named.check` gap and installation remain
outside this result. No eligibility or policy changed.
