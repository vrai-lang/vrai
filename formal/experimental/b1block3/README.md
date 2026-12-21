# F0029 experimental scalar expressions

Block 3 of #602 starts at 6db060666. The target consumer remains the
experimental certified search driver. All definitions here are downstream
of the frozen [source predicate and costs](../b1block2/CONTRACT.md).

## Typed lexical environments

[Typed](TypedFrame.lean) adds source types and producer hints to Aligned.
Every visible name has a source Boolean, integer or range type. The
machine hint can be absent or have the corresponding scalar shape.
This distinction matters after an unannotated conditional. Its producer
hint is absent. A previous hint for the same name must disappear. There
are no constant or tag declarations in the scalar profile.

[TypedParams](TypedParams.lean) constructs this environment from related
positional parameter values and distinct names. The proofs derive source
binding, the machine parameter list and scalar formal names.
Parameters.bindTyped preserves SourceTypes over an existing environment.
The signature proof assumes no named range aliases. [TypedLet](TypedLet.lean)
connects the update to the actual singleton localBindings loop. Extension
permits same-sort shadowing and arbitrary hidden staging preserves Typed.

[TypedContext](TypedContext.lean) separates optional layout hints from
the exact types required by Machine.Context. HasType.integer supplies
intLike and excludes Nat. Hint.safe excludes both Nat and every set
shape. InScope holds for the lexical context and the actual parameter
fold. It survives Context.extend and hidden argument staging.

The missing_type control proves that Aligned alone allows an integer
with unknown source type. Subtracting that local from itself then hits a
support gap before either operand runs. Typed rules out this environment.

## Structural result at checkpoint 2

[Flat.derive](FlatSource.lean) takes coverage by Slice, the frozen
Lex.resolve and measure results on the original expression, and Typed.
Slice describes proof coverage only. It covers arbitrarily composed
local reads, Boolean and signed integer leaves, integer less-than,
checked subtraction, pure conditionals with empty arm statements and
arbitrarily nested statement-free block expressions within the bounds.
The original measure still enforces flatness and literal limits.
No changes to eligibility, budgets or the producer are needed.

The [conclusion](FlatLeaf.lean) gives a source type, a compatible
machine hint, reader success, model evidence and agreement between
SourceSem.eval and Term.evalIn for every non-Nat destination, including
no destination.
Neither the reader result nor any target evaluation is a premise.
The only outcomes are equal scalar values or a source fault paired
with a machine error. Gaps have no witness.

* [FlatEvidence](FlatEvidence.lean) constructs Raw.Checked for the
  exact inline syntax and scope, including the unselected arm and the
  sibling type supplied by Raw.sibling. Inline.produce derives success
  at Raw.depth. Evidence.infer derives Machine.inferIn success for the
  actual term in every aligned context, including select and bind.
* [Flat.conditional](FlatIf.lean) first relates a select to the source
  guard and selected arm. When the producer can embed the whole tree,
  the proof rewrites its raw semantics to the same select on raw
  children. [Flat.paths](FlatRoutes.lean) identifies the exact term
  at no destination for arbitrary visible references and spans. Either
  result arm naming a scalar formal selects inline. Two let-local arms
  select the machine conditional, even with a formal guard.
* [Arithmetic](FlatArithmetic.lean) uses the left operand's inferred
  type to discharge source subtraction support. It derives both
  sibling hints, rules out the set-difference path and handles overflow.
* [Flat.root](FlatBlock.lean) covers an unannotated pure let and a
  continuation in Slice under the extended environment. It derives
  localBindings, the tail visit and agreement for the bound term and
  SourceSem.evalBlock. On initializer fault the continuation must still
  translate. Inhabitation supplies a typed environment for that static
  step. No value is fed to either evaluator on that path.

Written height H gives sufficient reader visits. Twice expanded height
H⁺ suffices for source types and evaluation here. A conditional spends
one source unit before the guard, two before the true tail and three
before the false tail, including its wrapper. Each additional
[empty block](FlatEmpty.lean) spends two source units, one for eval and
one for evalBlock. The reader can inline a shared block or recurse
once into its tail. At a measured body root,
membership in the bounded cost list gives H ≤ 240 and 2H⁺ + 12 ≤ 512.
The proof thus instantiates the actual 256 visits and 512 source units
without an external fuel hypothesis. The caller supplies membership
and Within for that root. Extracting these across a complete program
and deriving arbitrary helper bodies remain open.

## Discriminating controls

[Flat.Controls.arbitrary](FlatControls.lean) applies the same proof to
`let z = if b { x } else { y }; z - z` for either guard value, arbitrary
integer pairs, arbitrary ambient bindings and both layouts. In the second
layout two unannotated aliases shadow the formals. Their Int hints
survive and their scalar-formal status disappears. The proof checks
the selected value before subtraction and the zero result afterwards.
The conditional needs one reader visit inline and two for select.
Three source units suffice for the true arm. The false arm yields a
fuel gap at three and succeeds at four.

[The nested block control](FlatProducerControls.lean) adds one
statement-free block on the true side and two on the false side.
The exact source thresholds rise to five and eight. The frozen bound
gives ten. Both reader paths infer Int under arbitrary hidden staging.
Changing the unselected local to Bool in the evidence context rejects
both terms even though the source can return the other arm. The raw
producer also fails one unit below its own depth for this expression.

The extremes control uses `if x < y { y - x } else { x }` on the two
signed endpoints in both orders. The same compiled term faults on the
reached overflow and returns the maximum when the failing arm is masked.
These expression controls require no model fixture or packet.

## Structural leaf calls at checkpoints 3 and 4

[Leaf.call and Leaf.root](LeafCall.lean) instantiate Strict.call for
any positional list of call-free Slice expressions and a free helper
with a [covered body](LeafBody.lean). A body is a Slice tail, optionally
preceded by a single unannotated pure let with a Slice initializer.
The result exhibits the scoped function, its lookup, applyFn and visit
on the original call, evidence for the composed term, successful
Machine.infer in every aligned context, and Related for the actual
source and machine executions. Related excludes evaluation gaps.

The remaining inputs to the theorem are static facts and the caller
relation.

* [Valid](LeafDeclaration.lean) supplies syntax coverage, the lexical
  helper and body size readings, scalar return type and column, and a
  prior layout without tags, constants or named range aliases.
* Link supplies an ordinary, nonconstructor name, source lookup and
  equality of the compiled lookup to resolveValue in that prior layout.
  The latter is an equality of options. The proof derives success of
  scopedValue and rules out absence and recursive fallback.
* [Inputs](LeafActuals.lean) pairs each original parameter with one
  unnamed actual, checking legal names, sort, Slice, Lex.resolve and
  measure. The caller supplies Typed and a destination other than Nat.
  The proof derives the reader terms, Ready, Selected and distinctness.
* With the callee cost at its key, Leaf.measured recovers exactly the
  call's measure. Leaf.call needs callee height at most 256, written
  call height within reader fuel and twice expanded height plus 12
  within source fuel. Strict.call_room supplies the decreases for all
  arguments and the body. Leaf.root derives these bounds from Within
  and membership of both charges in a bounded list at 256 and 512.
  The examples use a local list with these two charges. The real
  program list contains enclosing declarations and methods. Propagating
  bounds from those roots to each call remains a worklist obligation.

[The staging proof](LeafEvidence.lean) types each argument with only
earlier hidden names added. Each temporary still has its expected
shape after staging. Revealing formals preserves all remaining
temporary reads. An inhabitant of the scalar signature supplies static
body evidence independently of the actual results. At runtime the
proof derives the child relation for every staged environment.
Strict.call evaluates actuals in order, stopping at the first reached
fault. On success the same declaration proof runs with the actual
bound parameters. Determinism identifies the same compiled body.
No call equality, successful actual list or executable comparison of
child or body results is required.

## Development applications and limits

[LeafGraphs](LeafGraphs.lean) extracts declarations and prior layouts
from fresh exports, checks the full syntax including spans against the
independent frame and checks the compiled entry against the production
plan. Taking syntax directly from the graph avoids unfolding the full
loader during constructor matching. The first attempt at that unfolding
hit the memory guard. Both versions used the same guard limit.

[LeafInstances](LeafInstances.lean) applies one theorem to the exported
declarations with **synthetic positional arguments**. [LeafOutcomes](LeafOutcomes.lean)
derives machine outcomes from the source expectations for arbitrary
ambient bindings, machine depth and call environment.

| Declaration | Result |
|---|---|
| Unchanged Die Hard min | Select with a less-than test, returning x when x < y and y otherwise for all integer pairs. |
| Fan choose_speed | Inline conditional in a pure let, returning x or y for either Boolean guard. |
| second | Calling with zero and caller x returns caller x, including 7, despite the first formal named x. |
| first | An unused second actual computing MAX minus the result of zero minus one always faults. The call still translates and infers. Placing the overflow under a Boolean guard faults on true and returns zero on false. |

For the shadowing case the reader refuses at one visit and succeeds at
two. The source returns fuel gaps at one and two units and succeeds
at three. The controls use subtraction to stay inside Slice.
Whole pour sites with jug field reads and addition, nested calls,
multiple lets and the global schedule still need structural proofs.
These are development examples. No independent challenge ran here.

[LeafBoundary](LeafBoundary.lean) checks scheduled lexical reading and
the original graph and frame crossing for both models. The old
order-sensitive accepts test inside Named.check still fails on the
implementation-first fan and passes on Die Hard. Installation remains
unchanged. The separate Block 1 replay regression requires raw IR,
guarded translation, finite and source checks on the same rows.
Die Hard and the simultaneous violation pass. The disabled requirement,
conflict, enabled fault, mixed fault and fault-only traces fail named
replay. The conflict still passes the old unguarded translation alone.
Nested continuation substitution, wrong occurrence and empty rows are
rejected. The #608 condition remains outside provider profiles.

## Reproduction and cost

Use this directory's justfile with absolute paths. Run freeze with
the accepted OPS-96 root and a fresh private output directory. Run
input-graphs with the installation and output. Run base, typed,
flat, leaf and declarations with lane_lean.py, stock Lean 4.37.0,
the merged cd26ecc94 library and that output. Finish with freeze.
For the replay regression use the Block 1 inventory, scope and replay
recipes in a separate output with the retained Block 1 input captures.
The author run invoked the equivalent single-threaded guarded probes
directly, with warnings as errors and a 16 GiB limit.

[TypedAudit](TypedAudit.lean), [FlatAudit](FlatAudit.lean),
[LeafAudit](LeafAudit.lean) and [LeafControlAudit](LeafControlAudit.lean)
walk 47 roots. No forbidden constants or imports appeared. The
Leaf.root walk reached 7,864 constants and 982 modules. Axiom lists
were subsets of propext, Classical.choice and Quot.sound. Ten
application and outcome roots additionally require Leaf.root,
Strict.call, Flat.derive and Leaf.evidence and reject imports of
ScalarSelection or ScalarSamples.

A fresh 43-module build took 42.07 summed process seconds with
startup, peaking at 699 MiB in one process. Five generic call modules
accounted for 444 Lean lines and 1.88 seconds. Their audit took 1.26
seconds. Five development and audit modules took 16.50 seconds.
The separate 15-module replay regression took 12.54 seconds and
peaked at 1,449 MiB. These measurements cover guarded proof builds
and controls. They establish no installed budget.

## Reassessment

Block 3 used 2,353 Lean lines across four checkpoints. The generic
leaf proof removed the recursive point checks for both helper shapes.
The next uncertainty is deriving the lookup and cost facts from one
ordered free-helper pass. A useful first test would establish the
prefix invariant for an earlier helper called by a later one in an
implementation-first file. It must keep both original crossings and
require no program-specific schedule.

Estimate 27 to 34 further checkpoints, excluding review queues,
signatures and any change to ordered fault observations. The reduction
from the Block 2 estimate is concentrated in local expressions and
leaf helpers. No installation or audit work is credited here.

| Remaining obligation | Checkpoints |
|---|---:|
| Field reads, addition, equality, inequality and Boolean operations with type support and faults | 2 to 3 |
| Global helper pass, nested calls, multiple lets and propagation of measured bounds | 2 to 3 |
| Actions, requirements, simultaneous writes, partial updates and ordered choice | 3 to 4 |
| Production, readiness, physical slots and bidirectional semantics including replay | 4 to 5 |
| Admission, domain checks and separate ordinary-checker worklist proof | 4 |
| Scheduled gate, provider selection, packet custody, closure, refusal and installed controls | 9 to 11 |
| Hardware measurements for repeated bounds and chunked covers | 1 to 2 |
| Dependency and copy audits, corpus comparison, freeze and challenge transfer | 2 |

Independent review and authorization for further work remain separate.
