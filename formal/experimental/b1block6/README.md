# F0029 automatic scalar expression proofs

Block 6 of #602 starts at 602a4e255. The experimental proof for
the certified search driver constructs one term for an expression and
proves it correct for every related state. The first exported example puts the
implementation before all six free helpers. It uses the same proof for
the initializer and every explicit field expression in the next action.

## CP1. How the three tables stay aligned

[Prefix](ScalarPrefix.lean) relates the lexical helper signatures and
the reversed charge table to the appended function list of a built
declaration prefix. The full source pass and original loaded frame stay
in scope. The invariant currently requires every earlier declaration to
have a covered leaf body.

`Prefix.select` inverts lexical lookup. The unique ordered entry fixes
the name, signature, source declaration, price and compiled lookup.
`Pass.Built.lookup` recovers the earlier layout, and `Pass.Source.lookup`
finds the declaration in the full frame. The proof returns the shorter
prefix for the callee. Every argument keeps the caller's entire prefix,
even when it names the same helper or a later one.

[Composition](ScalarComposition.lean) uses this selection with
`invokeAt`, `arguments`, `Strict.call` and the existing receiver-free
leaf proof. Four experimental Block 5 files factor out `ReadAt`, make
the child rules consume it and expose the signature lemma. The earlier
context-independent arguments specialize to this interface.

## CP2. Nested calls in the caller's prefix

[Receiver.recursive and Receiver.compile](ScalarRecursive.lean) cover
integer and Boolean literals, lexical paths, named receiver projections,
checked addition and subtraction, integer less-than and positional calls.
Any operand or actual may itself be a supported expression. The induction
descends in the source traversal depth. Each call enters its callee
through the earlier body proof. The executable `supported` test describes
proof coverage only. Eligibility, syntax and charging are unchanged.

The static inputs are the prefix invariant, coverage, field alignment,
the lexical and measured readings, an inhabitant of the input relation,
reader depth at least the written height and a request other than Nat.
The inhabitant supplies no execution outcome. The conclusion gives
successful production visit, typed evidence and inference in each
compatible scope, source type and support, hint safety, and related
evaluations under every hidden staging prefix with source fuel at least
twice the expanded height. A reached checked fault relates to an error.
An evaluation gap has no witness. Neither a compiled term nor a selected
helper is an input to this theorem.

[NestedGraph](NestedGraph.lean) extracts the original spans, binding and
field order from [nested.spock](nested.spock). It checks formation, the
independent load and frame agreement, receiver schema, leaf coverage,
readings and descent from the actual action. The action has height 8,
expanded height 11 and 111 charged nodes. All six RHS charges are absent
from the root list. [NestedAutomatic](NestedAutomatic.lean) derives the
ordered pass, finish and reorder, then applies the single compiler to
each expression. Its projection theorem follows the local binding through
a possible failing initializer for arbitrary related states. The source
fuel is 511 at the initializer and 509 at each RHS.

[Controls](NestedControls.lean) specialize that result after compilation.
With self.x equal to 8 and the local x equal to 7, the checks establish
the following outcomes on both sides.

| Written expression | Expected observation |
|---|---|
| `f(f(x))` | 5 |
| `early(later(x))` and `later(early(x))` | 6 and 0 |
| `second(0, later(x) + f(x) - self.x)` | 2. Capturing the first formal would give -12. |
| `first(x, risk(self.live, x))` | 7 when masked, fault when reached despite the unused second formal |
| `later(x) < f(x)` | true |

Only f precedes early. The inner later call fails separately with that
lexical prefix, charge prefix or compiled function list. It succeeds in
the caller. The two-call expression needs depth 3 for resolution, pricing
and production visit. Depth 2 fails each. The reached overflow needs at
most 16 source fuel, while 2 yields a gap. The identity check compares
all 31 lexical uses of the action, including target and use spans, against
the scheduled reading.

## CP3. Boolean operators, blocks and flat conditionals

The same induction now covers same-sort Int and Bool equality and
inequality, Boolean negation, statement-free blocks and the admitted
pure conditionals. [Comparisons](ScalarBoolean.lean) use sibling hints.
[Coverage](ScalarCoverage.lean) recovers the existing inline proof on
shared subtrees. [Branch](ScalarBranch.lean) also proves the select route
with receiver reads or calls. The induction quantifies over the cost
pass's flat permission. A conditional consumes it for all three children.

For a conditional at lexical depth n, the guard and then tail use n-1.
The written else block leaves n-2 for its tail. Production unwraps the
else and visits both tails at depth d-1. Source evaluation pays one
tick for the guard, two for entry into the then tail and three for entry
into the else tail, relative to the parent fuel. Each additional empty
block costs two ticks. Only the chosen branch runs.

[Receiver.residual](ScalarResidual.lean) proves that given successful
scalar lexical and cost readings, `supported` equals `statementFree`.
The remaining expression gap is a block containing statements, including
an admitted local binding anywhere in the expression. The theorem
says nothing about coverage of the callee body. No admission test changed.
[Route controls](ScalarRoutes.lean) exercise both hint modes on inline
and select, a receiver and nested calls, masked and reached overflow,
an admitted block with a statement, a refused nested conditional, and
distinct construct and fuel gaps. Two empty blocks around a local give
a fuel gap at four ticks and a value at five.

## CP4. Applications after freezing the rules at bde531861

[Batch](ExportBatch.lean) and [Walk](ExportWalk.lean) project expressions
from the independent frame. The traversal selects explicit writes after
one unannotated Int binding in an alternative and each statement-free
requested predicate tail. It skips shorthand and other alternatives.
It derives the ordered helper pass, lookup, reader and evaluation bounds
and calls `Receiver.compile` through `Site.Paid.emit`. The initializer
uses no hint. The RHS gets the destination column hint under the local,
with the original receiver intact. Both terms are related through a
strict bind even when the initializer faults. The predicate uses a Bool
hint. These results quantify over all matching states and hidden prefixes.

[One application](ExportApply.lean) uses the same proof for both exports.
The development variant reverses the two fields, uses a conditional
in each first actual and one assignment, and negates equality in the
predicate. [Identity controls](ExportControls.lean) check both bindings
and limits in order, predicate identity, occurrence 0 at physical slot 1,
each use sequence with original spans, and absence of all site charges
from the body roots. Crossing either layout or lexical reading fails.

| Frame projection | Original charged nodes | Changed charged nodes |
|---|---:|---:|
| `min(self.big + self.small, 5)` | 17 | 26 |
| `self.small - (big - self.big)` | 7 | 7 |
| `min(self.big + self.small, 3)` | 17 | 26 |
| `self.big - (small - self.small)` | 7 | 16 |
| `self.big != 4` | 4 | 5 |

The common traversal still takes static inputs. The two applications
discharge formation and budget, ready source load, original frame
agreement, clean initial layout with empty functions, schema for two
range columns, and leaf coverage for the one free helper. They check
the extracted site readings, statement freedom, column and local types,
method charges, actual root membership and height slack by reduction.
Lexical and measurement depths are 125 and 239 for initializers, 124 and
238 for RHSs, 127 and 241 for predicates. The associated source fuel is
509, 507 and 511. These extraction facts are checked on the exports.
A general derivation from arbitrary enclosing methods remains open.

## Reproduction and measurements

Use this directory's `graphs`, `nested-input` and `changed-input`
recipes in order with the pinned installation and a fresh private
output directory. Run `base`, `composition`, `recursive` and
`applications` in order with the lane guard, Lean executable, read-only
merged library and that output. `freeze` takes the accepted OPS-96 root
and the output. The separate Block 1 recipes are `inputs`, `inventory`,
`scope` and `replay`. This run retained the capture data for that group.

The two exports of each new input matched. All 67 earlier graphs matched.
The graph SHA256 digests are as follows.

| Export | SHA256 |
|---|---|
| Nested | `cfb68bd7878e07e804931d511f789d3d11ef95905126f5e41683740b54e66c9e` |
| Original | `9f7062d24b2c3ae5c29ac8192d152f582e6654d318941bfd847b7d41c46810ca` |
| Changed | `d6b7835a725c0718b1bdd5060a3eea15d2e44bacdcb19a016c6ab4d28cf367d1` |

Guarded single-thread timings sum one successful process per module,
including startup. The 104 modules took 135.82 seconds with a largest
process of 770 MiB. The earlier modules were reused after CP2.

| Group | Lean lines | Seconds |
|---|---:|---:|
| Earlier modules including four adjusted files | 41 added, 21 removed | 104.97 |
| Prefix, composition, recursive compiler and coverage | 651 | 3.47 |
| Common export traversal and binding proof | 237 | 0.84 |
| Nested fixture and application | 218 | 5.12 |
| Both layout applications combined | 63 | 3.22 |
| Nested, route and layout controls | 313 | 9.52 |
| Block 6 dependency and axiom audit | 92 | 8.66 |

The four adjusted modules took 1.39 seconds within the first row.
The separate 15 replay regression modules took 12.84 seconds, peak
1,450 MiB. [ScalarAutoAudit](ScalarAutoAudit.lean) checks 20 roots.
Both layout conclusions must reach the traversal, recursive compiler,
ordered lookups, operation rules, argument evidence, strict call,
inference and original crossing. Earlier pour and sample modules are
excluded, as is the nested example for the two layout results. Each
layout reaches 10,114 constants and 1,405 modules. The compiler reaches
9,359 constants and 1,018 modules. All 153 walks including prior audits
had zero forbidden constants and imports. Reported axioms were limited
to propext, Classical.choice and Quot.sound.

## Reassessment boundary

The projections do not prove action, record or method production.
General helper bodies beyond covered leaves, scalar statement blocks,
multiple locals, simultaneous updates and complete replay correspondence
remain open. No global termination result follows from the shorter
prefix alone. The implementation-first nested graph passes independent
crossing and fails the old order-sensitive `accepts` in `Named.check`.

No installation or policy changed. IR replay, guarded translated replay,
finite acceptance and the independent source report remain mandatory
on the same rows. The conflict control still fails the guarded final
expansion despite passing stock translated replay. The outer #608
continuation check and the OPS-96 freeze are intact.
