# F0029 structural B1 production, Block 10 CP4

[ProductionChecked.lean](ProductionChecked.lean) proves
`B1.V1.Production.produce`. For every original graph, invocation, header
and candidate, `Formed g c h q` and `Within q.cost` imply that some
`k` satisfies `Machine.produce g c.model = some k` and
`Produced g c h q k`. The corollary `classified` takes only
`classify g c = some q`. Both results include the original graph
crossing and the independent slot and policy agreement. No reader
success, load, lookup, candidate execution or individual proof tree
is an input.

## CP3 input and observations

[ProductionInput.lean](ProductionInput.lean) uses the reviewed load
closure at `670467489`. There is one original file. The admitted item
forms exclude a leading type declaration and the unique monomorphic
record excludes a generic family. Consequently both the type scan and
`genericPrefix` leave the ordered items unchanged. This also covers
files beginning with an implementation. The selected input has empty
assumptions and enabled deadlock checking.

[ProductionRequests.lean](ProductionRequests.lean) takes the original
occurrence, its path and the loaded method from the same index. Only
the globals move in the lexical schedule. The invariant entry is
unchanged. A method reference must name a non-action declaration.
`Resolved.lookup` gives the exact body in the actual final program.
[ProductionOrder.lean](ProductionOrder.lean) follows
`Program.position` from the reference at index `i` to that body at
physical index `δ + i`. The inventory determines whether the generated
prefix has zero or one slot. The witness preserves written policy,
source spans and duplicate ordinals. The generated predicate and every
requested result are compared in order for every matching row.
`observe` maps holds and fails to Boolean successes, faults to errors
and gaps to none. The comparison maps every target result to some,
so even a single source gap prevents equality.

## CP4 checked program and start

[ProductionEvidence.lean](ProductionEvidence.lean) builds the actual
`Machine.Source` and all ten `Derivation` fields. The two actions use
their original reads. Action helpers, constants, range aliases and
assumptions have empty evidence. For each final global function,
[ProductionGlobals.lean](ProductionGlobals.lean) recovers the declaration
and earlier layout from the ordered pass. The successful lookup selects
the same code that `Free.Compiled.infer` types in parameter scope.
The method and predicate tables cover even unused methods.
[ProductionBounds.lean](ProductionBounds.lean) types every generated
column projection and the packed conjunction before adjoining the
named requests in their own order.

`Machine.produce_complete` fixes the returned checked program.
`Plan.equations` retains that exact plan, both actions, empty constants
and assumptions, checked load, deadlock policy and physical offsets.
It uses `Checked.initial`, `Checked.successors` and
`Checked.observations` to expose the emitted initial expansion,
ordered transitions with multiplicity and fault bit, and full predicate
list on arbitrary matching pre-states.

The generic production modules were frozen at `419d2d4a8`.
[ProductionStart.lean](ProductionStart.lean), frozen separately at
`0fc1a1480`, is a downstream check against the three start modules
from `a43ae8ffd` (unchanged since `2407398ae`). Its review is separate.
The module reuses `Bridge.singleton` on the same load, identifies the
final layout by deterministic first-pass equality, and compares both
actual action reads with `Origin.plans` at the produced method table.
It supplies the missing plan equalities to `Pairing.checkedInit` and
`Pairing.ready`. The result is exactly `([value σ], false)` for the
source start row and `Finite.ready k = true`. The main production proof
has no bridge imports.

## CP4 evidence and boundaries

[ProductionExports.lean](ProductionExports.lean) uses the classifier
proof alone for unchanged Die Hard and Reservoir. The dependency
walk rejects use of the old computed frame or sample replay lemmas.
Separate [reduction controls](ProductionReplay.lean) force the real
producer, load, emitted initial actions and predicates. Die Hard has
one generated slot and one named slot. Reservoir has one generated
slot and two occurrences of `level`, with an unused method checked
once. The controls distinguish a range failure in one field from
a failure of the named test in the other.

[Order](order.spock) requests `[q,p,q]` against declarations
`[p,unused,q]` at offset zero. Its typed graph mutation copies the
entire first reference into the third position, including every span.
The two positions remain distinct. Swapping their site identities
fails the crossing. Swapping bodies while preserving keys changes
the evaluated list. Both original and copied-span graphs yield
false, fault, false. The independent source diagnoses predicate fault
1 ahead of false 0. The generic result concerns complete observations
and makes no first-failure or safety claim.

Four production walks and two separate start walks found zero
forbidden constants or imports. The production root reached 12,764
constants and 1,094 modules. The start root reached 12,836 constants
and 1,481 modules. The 18 axiom reports in these audits contain only
`propext`, `Classical.choice` and `Quot.sound`. All four exports were
reproduced byte for byte. The seven retained cases and six retained
walks passed. Executed-IR continuation exclusion and the four replay
checks remain mandatory. OPS-96 matched byte for byte. The existing
order-sensitive `Named.check` still needs integration with scheduled
checking. This block changes no admission, installation, policy or
trust boundary.

## CP1 and CP2 intermediate result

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

## Reproduction

Use Block 9's compiled base through its examples and both pinned
overlays. This directory's `alarm` takes the pinned installation and
external output directory. Run `order` with the same arguments.
`declarations` and `inline` take the guard,
Lean executable, merged library and output directory, in that order.
Continue with `load`, `requests` and `production` using those arguments.
The optional `start` check takes the same arguments. The two overlay
recipes unpack pinned sources in distinct fresh output subdirectories.
`retained` takes the same arguments with Block 1's separate rows directory
as the last argument. `freeze` takes the accepted OPS-96 root and the
Block 10 output directory. Use Block 9's `exports` with a fresh directory
to repeat the two original graph comparisons.

The author ran the export, overlay and freeze recipes and the individual
`lane_lean.py` invocations from the feasibility `probe` recipe with
warnings treated as errors. Nested shell execution could not open the
shared guard lock in this environment. Direct guarded invocations
worked. These incremental measurements sum the
final successful module wall times and report the largest single-process
peak, rounded up. They exclude rebuilding the earlier library.

| Group | Modules | Seconds | MiB |
|---|---:|---:|---:|
| Generic declaration, table, input and resolution | 4 | 1.39 | 369 |
| Shared export application | 1 | 0.32 | 542 |
| Alarm and program observations | 2 | 4.63 | 659 |
| Dependency and axiom checks | 1 | 4.09 | 714 |
| Retained replay and audit | 3 | 4.84 | 1450 |

| Increment since CP2 | Modules | Seconds | MiB |
|---|---:|---:|---:|
| Pinned source load overlay | 18 | 7.43 | 379 |
| Generic input through checked observations | 8 | 2.64 | 357 |
| Shared production application | 1 | 0.32 | 532 |
| Order mutations and emitted-model reductions | 2 | 6.33 | 1009 |
| Production audit | 1 | 3.49 | 741 |
| Separate start overlay, composition, application and audit | 6 | 3.48 | 732 |
| Retained replay and audit rerun | 3 | 5.76 | 1451 |
