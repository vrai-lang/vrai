# F0029 receiver expressions in positional arguments

Block 5 of #602 starts at c46776ff1. These experimental lemmas give the
certified search driver a structural proof of positional calls and the
explicit assignment expressions following them. CP2 reached the first
argument. CP4 covers both original calls and both subtraction expressions.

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

[ReceiverSum](ReceiverSum.lean) gives the next scalar induction three
rules for the same semantic conclusion, `Derives e`. For any field
agreement, successful lexical reading and measurement, and related
environment, it gives the hint and, at sufficient depth for a non-Nat
request, a successful visit with evidence for the emitted term. The
term can depend on the reader request. Its support, type and evaluation
proofs work for every sufficient source fuel and hidden argument prefix.

* `Derives.project` recovers the field index from lexical resolution.
  `Rel.readField` and `Rel.derive` supply the visit and semantics.
* `Derives.add` uses two child induction hypotheses. It recovers the
  operand kinds and charges, visits with sibling hints and applies
  [Result.add](ReceiverAddition.lean), including either reached fault.
* `Derives.flat` lifts the existing `Flat.derive` for every receiver-free
  `Flat.Slice`. Visit determinism identifies the same term after staging.
  The frozen syntax and eligibility checks stay unchanged.

[SumControls](SumControls.lean) checks the same sum on two mixed layouts.
It checks ordered paths at positions (0,2) and (1,0) because commutativity
would hide switched operands. A receiver-free subtree in
`(x - 2) + self.x` uses the original local and subtraction proofs to
give 47 with local 42 and field 7. Other checks cover MAX minus one plus
one, MAX plus one, reader exhaustion and short source evaluation. At
source depth one the sum reports a fuel gap. At two the field support
check reports a construct gap. Neither can justify an arithmetic fault.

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
covered free leaves, the argument induction hypothesis and written syntax.
The syntax identifies the original next method, branch, helper declaration
and first Int parameter.
It includes independent lexical reading of the call-free argument in a
receiver environment with no locals or helper uses. Both graph applications
discharge these premises, including the induction hypothesis, by applying
the same addition and projection rules to the original argument nodes.
The generic proof derives the ordered helper pass, cost and source
lookups, compiled parameter, reordered function and argument budget.
It allows arbitrary subsequent receiver method lists.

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

## CP3. One term across related states

[ReceiverArgs](ReceiverArgs.lean) inducts over the ordered arguments,
original formals, lexical results and charges together. It reconstructs
the positional children, including their original spans, and derives
readiness, evidence in `Receiver.Scope` and related evaluation under
arbitrary hidden prefixes. [ReceiverEvidence](ReceiverEvidence.lean)
preserves the caller scope while staging the arguments and retrieves
them under fresh temporary names before binding any formals. The free
body reuses the original receiver-free evidence.

[Receiver.invoke](ReceiverCall.lean) takes a linked leaf, agreement on
fields, lexical and cost readings, a derivation for each child, an
inhabitant of the input relation, sufficient reader depth and a non-Nat
request. It derives the compiled function, `applyFn`, `visit`, inference
and a single term with `Result` for every related state. The inhabitant
need not be reachable or return a value. Reader determinism fixes the
term. `Strict.call` handles ordered evaluation and reached faults.
[Receiver.locate](ReceiverLookup.lean) uses the original declaration,
source load, ordered pass and bounds to supply the link. A lookup
equality with the resolver is useful only together with the independent
leaf compilation proof.

[CallControls](CallControls.lean) specializes this proof. After staging
an earlier argument of 0 for formal x, the later argument still reads
caller x of 42 and self.y of 1, returning 43. A reached unused argument
overflows. An untaken branch masks the same arithmetic failure. The
free body cannot read the caller receiver. Source fuel one gives a gap
and reader depth zero gives no term, while adequate fuel gives the
checked fault.

## CP4. From the enclosing action to the written RHS

[Receiver.insideCall](ReceiverMethod.lean) runs the ordered free helper
pass, locates the entry, derives the call charge from the original
action and obtains `Machine.actionValue`. Its static inputs are formation
and bounds, a ready independent load, schema and clean initial layout
with no functions, covered free leaves, identity of the next method,
enclosing syntax, helper membership and name, lexical reading, and
child derivations. The body is a choice with a branch-local call
initializer. The proof allows arbitrary subsequent method lists.
The [two applications](PourCalls.lean) discharge these premises from
the exported graph. Neither assumes a compiled method or successful
argument, inserts a root, or uses the earlier first-argument theorem.

[ReceiverLet](ReceiverLet.lean) additionally takes a simple written
pattern and legal lexical extension, a written destination with an Int
column, and lexical reading and structural derivation for that RHS.
`Applied.binding` identifies the real `SourceSem.run` and
`Machine.statements` continuations. `Inside.fieldSize` descends through
the choice, branch, record and assignment from the same charged body.
The record tail runs at 509, record evaluation starts at 508 and the
explicit RHS at 507. Each RHS costs (4,0,4,7). `Continued` retains the
original self for every local integer and hidden prefix. The assignment
theorem composes the actual initializer with the individual RHS and
proves inference and evaluation of the resulting scalar bind. The
subtraction rule uses the left child's source type to establish integer
support and its hint to rule out machine set difference.

| Arm | Second actual | Local declaration | Explicit RHS | Destination |
|---|---|---|---|---|
| 4 | 5 [730,731) | big [697,700) | [770,799) | small |
| 5 | 3 [886,887) | small [851,856) | [919,950) | big |

[PourIdentity](PourIdentity.lean) checks each use against the original
ordered lexical reading, including the distinct local and field
declarations of the same spelling. [PourAssignments](PourAssignments.lean)
applies the proof to both originals. A separate export reverses the
field declarations. The first arm and free declaration stay identical.
The same child and RHS derivations then target small at slot 0 instead
of slot 1. [PourControls](PourControls.lean) observes 0 for the small RHS
at (1,3) and 3 for the big RHS at (5,1). Reading the new value in place
of the old field would yield 3 and 5 respectively. MAX plus one faults
in the initializer outside the reachable rectangle.

## Checks and cost

Use this directory's [justfile](justfile) with a fresh external output,
the frozen installation and merged library. Run `graphs`, `base`, `fields`,
`sums`, `calls`, `pours` and `freeze`. Give the compiler recipes absolute
paths for the lane guard, compiler, library and output. For retained
captures use the Block 1 `inventory`, `scope` and `replay` recipes in a
separate output directory. The Block 2 `strict-calls` recipe contains
the separate `ScalarDevelopment` diagnostic.

The author run used the graph and freeze recipes and equivalent direct
lane guard invocations, one module per process, single threaded with
warnings as errors and a 16 GiB limit. The sandbox denied the slot lock
through the recipe wrapper. Direct guarded invocations succeeded. All
66 prior graph exports matched. The 60 unchanged modules from the CP2
build and the 28 rebuilt Block 5 modules totalled 103.75 seconds across
successful processes including startup. The largest was 747 MiB.
The 15 unchanged replay regression modules from CP2 took 11.81 seconds
with a largest process of 1,449 MiB.

| Block 5 work | Lean lines | Seconds |
|---|---:|---:|
| Receiver and expression proofs | 626 | 2.21 |
| Budgets, staging, calls and local continuation | 1,051 | 3.88 |
| Export applications, controls and audits | 1,102 | 35.83 |
| Installation | 0 | Unmeasured |

[FieldAudit](FieldAudit.lean), [SumAudit](SumAudit.lean) and
[CallAudit](CallAudit.lean) walk 53 roots. All had zero forbidden
constants and imports. The original assignment proofs reached 9,804
and 9,802 constants and 1,400 modules each. The call and assignment
checks require the ordered pass, structural argument proof, strict
call, receiver-aware evidence and leaf compilation. The latter checks
also require the actual binding, field charge descent, extension and
subtraction proofs. The new applications reject dependencies on the
first-argument wrappers, standalone root lemma, earlier sample modules
and full-plan producer. Axioms were limited to propext, Classical.choice
and Quot.sound.

## Reassessment boundary

The two original call and RHS applications have no open premises.
The generic rules still need the static facts listed above. An induction
for all admitted programs would need to derive them at each use,
including general nested calls. The RHS proof isolates one computation
under the let. Shorthand writes, assembling simultaneous records, method
production, action and candidate correspondence, ordinary-checker
completeness and installation remain open.

The separate diagnostic matched 144 ordered candidates over 24 Die Hard
states and 60 candidates over 60 fan states. The order-sensitive
`Named.check` still rejects the implementation-first fan at its
`accepts` guard. Any integration must preserve the original graph and
frame crossings, all four checks on the same rows (IR, guarded translated
replay, finite acceptance and independent source report), and the outer
#608 continuation guard. The OPS-96 freeze matched. No installed cap,
trust, policy or eligibility changes are included.
