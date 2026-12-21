# F0029 receiver expressions in positional arguments

Block 5 of #602 starts at c46776ff1. These experimental lemmas supply
the first argument of a future scalar call proof for the certified
search driver. CP2 stops at the hidden binding of that argument.

## CP1. Receiver and local scopes

[ReceiverState](ReceiverState.lean) relates the original field declarations
(including names, types, order and spans) to the source frame, layout
columns and packed receiver. The nonempty schema has distinct names,
no outer record, and one scalar kind per declaration. The source has a
named record. The target has a right-associated product, or a bare scalar
for one field. The independent values agree pointwise on the carrier.
An Int carrier includes range fields. Range membership and reachability
are separate obligations.

`Rel` adds this receiver to the existing typed locals. `Scope` requires
the packed type at `self` in the evidence context. Both survive hidden
argument staging and legal local extension. A free callee starts with
no source receiver. The reader refuses receiver access even if the
machine still has the caller's value in its ambient environment.

[ReceiverProjection](ReceiverProjection.lean) reuses `B0.project_get`
for the path. A separate induction derives mixed-shape evidence and
evaluation at every position. [ReceiverField](ReceiverField.lean)
derives the original named read, support, type, hint, receiver-enabled
visit, `ValueIn`, successful inference and related evaluations. All
receiver-free interfaces remain unchanged.

The [controls](FieldControls.lean) use three exported records. They
check a singleton Int, reordered Int, Bool and range columns, a missing
receiver, and a local x of 42 alongside self.x of 7 after arbitrary
hidden bindings. Exchanging the 7 and 2 payloads preserves both integer
shapes but breaks value agreement.

## CP2. Checked sums in the original graph

[ReceiverAddition](ReceiverAddition.lean) composes child derivations,
including a fault in either reached child. [ReceiverSum](ReceiverSum.lean)
derives the result by induction over field reads, locals, integer literals
and nested additions. Typing and charges use the frozen source readers.
[SumControls](SumControls.lean) checks MAX minus one plus one, MAX plus
one, reader exhaustion and short source evaluation. At source depth
one the sum reports a fuel gap. At two the field support check reports
a construct gap. Neither can justify an arithmetic fault.

[ReceiverBudget](ReceiverBudget.lean) starts at a charged action method.
Its covered path is an empty statement list, an unbound choice and a
branch block with one unannotated let whose RHS calls a free helper.
The first positional argument inherits room through the original
method, choice, block, statement and call charges. The source starts
at 512, runs the choice at 511 and the arm at 510, evaluates the let
initializer at 509 and the first argument at 508. The expression reader
starts at 256 and visits the argument at 255. These bounds concern
the expression at that site. No action execution theorem is assumed.

[ReceiverSite](ReceiverSite.lean) takes formation and independent bounds,
a ready source load, schema, a clean initial layout with no functions,
covered free leaves, and written syntax. The latter identifies the
original next method, branch, helper declaration and first Int parameter.
It includes independent lexical reading of the call-free argument in a
receiver environment with no locals or helper uses. Both graph applications
discharge these premises. The generic proof derives the ordered helper
pass, cost and source lookups, compiled parameter, reordered function and
argument budget. It allows arbitrary subsequent receiver method lists.

[ReceiverStage](ReceiverStage.lean) fixes one term before quantifying
over related states. It derives `Strict.Ready`, inference of the ascribed
child under every hidden prefix, and the singleton `Strict.Runs` result.
[ReceiverOutcome](ReceiverOutcome.lean) observes the hidden bind with
an arbitrary continuation. A successful sum saves the exact integer.
Overflow fails before the continuation runs.

[PourGraph](PourGraph.lean) reads both uses from the original next body.
[PourResults](PourResults.lean) proves `firstResult` and `secondResult`
for arbitrary related states. Every integer pair has such a representation.
The proof uses no state enumeration. The export matched the retained
graph with SHA256 9f7062d24b2c3ae5c29ac8192d152f582e6654d318941bfd847b7d41c46810ca.

| Original zero-based arm | Call span | Sum span | First formal | Remaining literal |
|---|---|---|---|---|
| 4 | [703,732) | [707,728) | m [322,323) | 5 |
| 5 | [859,888) | [863,884) | m [322,323) | 3 |

Both use lists match the original ordered reading. Crossing the arms
fails identity. In height, action, expanded and node order the next
body costs (9,3,9,78), each call (4,0,5,17), and each sum (3,0,3,5).
Neither call nor sum is among the four original roots.

## Checks and cost

Use this directory's [justfile](justfile) with a fresh external output,
the frozen installation and merged library. Run `graphs`, `base`, `fields`,
`sums` and `freeze`. Give the compiler recipes absolute paths for the lane
guard, compiler, library and output. For retained captures use the Block 1
`inventory`, `scope` and `replay` recipes in a separate output directory.

The author run used the graph and freeze recipes and equivalent direct
lane guard invocations, one module per process, single threaded with
warnings as errors and a 16 GiB limit. All 62 prior graph exports matched.
The 76-module build took 79.23 seconds summed across successful processes,
including startup, with a largest process of 747 MiB. The 16 additions
accounted for 17.40 seconds. The separate 15-module replay regression
took 11.81 seconds with a largest process of 1,449 MiB.

| New work | Lean lines | Seconds |
|---|---:|---:|
| Receiver and expression proofs | 570 | 2.84 |
| Budget, staging and helper connection | 341 | 1.48 |
| Export applications, controls and audits | 538 | 13.08 |
| Installation | 0 | Unmeasured |

[FieldAudit](FieldAudit.lean) and [SumAudit](SumAudit.lean) walk 26 new
roots. All had zero forbidden constants and imports. Both observed results
reached 9,498 constants and 1,394 modules each. The application gates
require the ordered helper pass, body descent, projection, addition and
strict staging proofs. They exclude the standalone root lemma, full-plan
producer and earlier sample modules. Axioms were limited to propext,
Classical.choice and Quot.sound.

## Reassessment boundary

The second argument, full applyFn and Strict.call composition, let-bound
subtraction and simultaneous record updates remain open. So do method
production, action and candidate correspondence, general nested arguments,
ordinary-checker completeness, installed admission and independent audit.
The 24-state comparison remains diagnostic. No installed cap follows
from these measurements. The order-sensitive Named.check gap remains.
All four same-row checks and the separate #608 continuation guard remain
in force. The OPS-96 freeze matched. No trust, policy or eligibility
changes are included.
