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

The call rule in Block 2 still has recursive hypotheses. Instantiation
for helpers, program production, installation and independent challenge
work are outside this checkpoint. The order-sensitive Named.check gap,
four required replays, #608 guard and frozen B0 boundary are unchanged.

## Reproduction

Use this directory's justfile with absolute paths. Run freeze with the
accepted OPS-96 root and a fresh private output directory. Run base,
typed and flat with lane_lean.py, stock Lean 4.37.0, the merged cd26ecc94 library
and that output directory. Finish with freeze. The recipes use the
single-threaded guarded probe with warnings as errors and a 16 GiB
memory limit. [TypedAudit](TypedAudit.lean) and [FlatAudit](FlatAudit.lean)
walk constant and import dependencies and print axioms for 29 roots.
Independent review remains separate.

A fresh local run built 16 prerequisites and 16 new modules. Summed
guard wall time including process startup was 23.08 seconds. The largest
process peaked at 623 MiB. The eight structural expression modules took
5.26 seconds of the total. These measurements concern proof compilation.
