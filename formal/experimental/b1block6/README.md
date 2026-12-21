# F0029 automatic scalar expression proofs

Block 6 of #602 starts at 602a4e255. At CP2 the experimental proof for
the certified search driver constructs one term for an expression and
proves it correct for every related state. The exported example puts the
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

## CP2. What is proved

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

## Reproduction and costs

Use this directory's `graphs` and `nested-input` recipes with the pinned
installation and a fresh private output directory. Run `base`,
`composition`, `recursive` and `applications` in order with the lane
guard, Lean executable, read-only merged library and that output.
`freeze` takes the accepted OPS-96 root and the output. In a separate
capture directory the Block 1 recipes are `inputs`, `inventory`, `scope`
and `replay`. This run reused the retained capture data for that group.

The two fresh nested exports matched. The graph SHA256 is
`cfb68bd7878e07e804931d511f789d3d11ef95905126f5e41683740b54e66c9e`.
All 67 earlier graph exports matched. Guarded single-thread measurements
sum successful process wall time including startup. The 95 modules took
121.12 seconds with a largest process of 760 MiB.

| Group | Lean lines | Seconds |
|---|---:|---:|
| Earlier modules including the four adjusted files | 41 added, 21 removed | 104.97 |
| Prefix, composition and recursive theorem | 246 | 1.22 |
| Export application and controls | 364 | 9.04 |
| New dependency and axiom audit | 62 | 5.89 |

The four adjusted modules account for 1.39 seconds within the first row.
The separate 15 replay regression modules took 12.84 seconds, peak
1,450 MiB. [ScalarAutoAudit](ScalarAutoAudit.lean) walks 13 roots and
requires the ordered lookups, strict call, argument evidence and generic
operation rules. The compiler reaches 9,279 constants and 1,015 modules.
The closed application reaches 9,886 constants and 1,400 modules.
All 146 walks including prior audits had zero forbidden constants and
imports. The reported axioms were limited to propext, Classical.choice
and Quot.sound.

## Reassessment boundary

The automatic induction still excludes equality, inequality, negation,
empty blocks and pure conditionals. The masked test uses the existing
conditional proof inside a covered leaf. General calls in helper bodies,
multiple local bindings, simultaneous record assembly, action and method
production and complete replay correspondence remain open. No global
termination result follows from the shorter prefix alone.

The original graph passes the independent crossing and fails the old
order-sensitive `accepts` guard in `Named.check`. No installation or
policy changed. The four checks on the same rows remain mandatory,
including the guarded final translated expansion alongside IR replay,
finite acceptance and the independent source report. The outer #608
continuation check and the OPS-96 freeze are intact.
