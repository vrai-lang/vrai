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
positional parameter values and distinct names. It derives the actual
source binding, machine parameter list and scalar formal names. The
signature proof also assumes no named range aliases. [TypedLet](TypedLet.lean)
connects the update to the actual singleton localBindings loop. Extension
permits same-sort shadowing and arbitrary hidden staging preserves Typed.

The missing_type control proves that Aligned alone allows an integer
with unknown source type. Subtracting that local from itself then hits a
support gap before either operand runs. Typed rules out this environment.

## Reproduction

Use this directory's justfile with absolute paths. Run freeze with the
accepted OPS-96 root and a fresh private output directory. Run base and
typed with lane_lean.py, stock Lean 4.37.0, the merged cd26ecc94 library
and that output directory. Finish with freeze. The recipes use the
single-threaded guarded probe with warnings as errors and a 16 GiB
memory limit. [TypedAudit](TypedAudit.lean) walks constant and import
dependencies and prints axioms. Independent review remains separate.
