# F0029 Boolean methods, Block 10 CP2

The intended consumer is the experimental B1 source translator.
`B1.V1.Methods.resolve` in [PredicateInline.lean](PredicateInline.lean)
proves that `Machine.resolveInline h.items u` returns a program on the
original declaration order. The same program is the successful result
of `Pass.remaining`. The theorem is conditional on the following facts.

| Input | Role |
|---|---|
| `Formed g c h q` and `Within q.cost` | Original header, lexical reading, unique declarations and measured budgets |
| `SourceSem.load g c.model = .ready ctx starts` | Independent source context. Proving load, including the scan of unused bodies, stays separate. |
| `Actions.Crossed g c h ctx u` | Actual input selection, empty domains and given bindings, owner and action keys, equality of the loaded state and method list, and equality of the two selected declarations with the loaded actions |

No method table, success of a body evaluation, extra action helper,
selector, charge, or successful request lookup is supplied. The two
exports compute the inputs and also retain their independent source
inventory, slot and policy crossings.

## Direct read and loop

[PredicateDeclaration.lean](PredicateDeclaration.lean) uses the original
method's lexical result and charge. With the completed globals and any
preceding method table, the reader scopes the receiver with no parameters,
reads the local definitions at depth 256 and the tail with a Boolean
hint, and folds the definitions around that tail. The scalar recursion
and ordered local proof give a single term. A schema inhabitant supplies
the initial typing witness. Evaluation quantifies over **every matching
state**, depth and call environment. At source budget 512 the block
spends one tick before its children. The result relates equal Booleans
or a source fault and a target error. A gap has no witness.
`Direct` records the successful `scopedValue` read, the resulting direct
`resolveValue` read and both `Machine.Method` and `Machine.Predicate`
evidence. No recursive stub is needed.

[PredicateTable.lean](PredicateTable.lean) follows the real
`forIn h.methods last B0.methodStep`. For each predicate, `Sequence`
retains the direct read at the prefix already appended. The complement
of the two action selectors equals the list filtered by function kind.
Only the two selected actions can be actions, so the extra helper loop
returns the empty list. The layout changes only in its methods field.

* `Resolved.table` gives exact keys in declaration order, uniqueness,
  the ordered key and body pairs and dependent method evidence.
* `Resolved.lookup` identifies the entry in that table, its actual
  preceding methods and the same term in both lookups. A matching
  owner and member also give the corresponding `Program.lookup`.
* [PredicateInput.lean](PredicateInput.lean) uses the selected input's
  reconstructed entries and nonempty source inventory to derive the
  final request-presence guard. This does not resolve the request list.
* `resolve` instantiates the actions from Block 9's `BuiltPair` with
  exactly those methods and empty action helpers. The program retains
  both action reads, their evidence and ordered candidate and fault
  agreement, the original global functions, and the generated bound.

## Evidence and limits

[PredicateExports.lean](PredicateExports.lean) applies the shared proof
to Die Hard and Reservoir. Fresh exports reproduced both graphs byte for
byte. The computed tables contain `[not_solved]` and `[unused, level]`.
Reservoir requests `level` twice. Swapping the two Boolean bodies keeps
the keys but changes the result for `level` at the same input.
[Alarm](alarm.spock) exercises two shadowing lets, a helper in the guard,
masked overflow, reached overflow and the exact signed upper boundary.
The direct read and the program table agree on these cases. A malformed
specification method makes `resolveValue` fail while the singleton loop
still returns success with no method. The control checks both outcomes.
Wrong receiver and source fuel exhaustion have separate checks.

Six dependency walks passed. The generic resolution root reached
10,968 constants and 1,065 modules, and the exported table theorem
reached 11,231 constants and 1,449 modules. Neither reached forbidden
constants or imports. The 13 axiom reports contain only `propext`,
`Classical.choice` and `Quot.sound`. The separate retained seven-case
suite passed with the four replay checks and the executed-IR continuation
exclusion intact. The OPS-96 freeze matched byte for byte.

The boundary is `resolveInline`. Input dispatch through `resolveInput`,
ordered request traversal and full predicate-list agreement, assumptions,
the complete source derivation, production, finite readiness and issuance
remain open. The order-sensitive `Named.check` integration gap remains.
There are no admission, driver or installation changes.

## Reproduction

Use Block 9's compiled base through its examples and both pinned
overlays. This directory's `alarm` takes the pinned installation and
external output directory. `declarations` and `inline` take the guard,
Lean executable, merged library and output directory, in that order.
`retained` takes the same arguments with Block 1's separate rows directory
as the last argument. `freeze` takes the accepted OPS-96 root and the
Block 10 output directory. Use Block 9's `exports` with a fresh directory
to repeat the two original graph comparisons.

The author ran the export and freeze recipes and the individual
`lane_lean.py` invocations from the feasibility `probe` recipe with
warnings treated as errors. These incremental measurements sum the
final successful module wall times and report the largest single-process
peak, rounded up. They exclude rebuilding the earlier library.

| Group | Modules | Seconds | MiB |
|---|---:|---:|---:|
| Generic declaration, table, input and resolution | 4 | 1.39 | 369 |
| Shared export application | 1 | 0.32 | 542 |
| Alarm and program observations | 2 | 4.63 | 659 |
| Dependency and axiom checks | 1 | 4.09 | 714 |
| Retained replay and audit | 3 | 4.84 | 1450 |
