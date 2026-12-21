# F0029 scalar source contract for Block 2

The scope of this cut is #602. [ScalarAdmission](ScalarAdmission.lean)
defines Spec over source graph, invocation and reading. The reading
contains its original layout, lexical uses and source charges. Eligible
quantifies over readings. classify_iff and eligible_iff prove the
executable decisions in both directions. Changing the graph's lowered
outcomes has no effect. Ordinary checker acceptance, semantic crossing,
production, replay, execution identity and installation are separate
obligations. No unique refusal catalogue is claimed.

## Source rules

* Use one file, state record, implementation and inline model. Reject
  record names `Self`, `Bool`, `Int`, `Nat`, `Map`, `Set`, `Seq` and `Option`.
  Require exactly `init`, `next`, `invariants` in that order, optionally
  followed by `deadlock = true`. Only explicit true has a written site.
  Preserve the original request map without sorting. A complete literal
  initializer is required.
* Use Bool, Int and direct nonnegative inclusive integer fields with
  ordered endpoints. Write each endpoint as an Int leaf. Require every
  signed Int leaf to be in [−2⁶³, 2⁶³−1]. A direct negative signed leaf
  is allowed in an expression. Unary minus is excluded even on zero.
  Subtraction remains an expression with two operands.
* Scalar forms are literals, locals, receiver fields, Boolean negation,
  same-sort equality and inequality, integer less-than and checked
  addition and subtraction. Both children must form. Overflow is an
  evaluation fault. Flat pure if has a guard and two statement-free
  arms, with no conditional nested in the guard or either arm. Check
  unselected branches too. Exclude action if and short-circuit operators.
* Reuse Lex.resolveAll for the full binding and sort check, including
  unused bodies, positional pure calls, same-sort shadowing, unannotated
  lets, action require, nonempty ordered choices, shorthand and partial
  returns with a receiver base. The schedule gives it all free helpers
  in their written relative order before the implementation. A helper
  may call only earlier helpers. Methods see all helpers. Only the
  lexical traversal uses this order. Neither source identity nor the
  graph passed to any other consumer changes.
* The [syntax and cost traversal](ScalarCosts.lean) narrows the operator,
  conditional and endpoint cases. Its table contains only sizes of
  earlier bodies. No consumer's evaluation result, type hint, recorded
  translator state or supplied schedule enters the predicate.

## Inclusive bounds

Use the six proposed language charges from the design at ee875956e.
For a leaf H = H⁺ = N⁺ = 1. Each parent adds one to maximum child
height and one to summed child size. Charge blocks, statements,
operators, choice, call, designator, record, written field, shorthand
and field receiver. For expanded height and count only, include the
previously measured body at every call. Sum over every root, including
unused helpers. A counts choice, record and action blocks on a path,
excluding the outer method block. See total for the aggregate.

| Charge | Maximum | Evidence at the edge |
|---|---:|---|
| Fields plus two | 1,000 | 998 and 999 |
| Sum of inclusive field widths | 4,096 | Two actual field intervals on each side |
| Written height H | 240 | 240 and 241 |
| Action height A | 128 | 128 and 129 |
| Evaluation charge 2H⁺ + 12 | 512 | Expanded heights 250 and 251 |
| Expanded nodes N⁺ | 65,536 | Two actual graphs differing by one Boolean negation |

The cost scan uses 241 visits to observe the height boundary. The
inherited lexical pass has its own earlier limit of 127 expression
visits per path, tested with 126 and 127 nested negations over a leaf.
Height and action charge edges are tested in isolation. They need not
be reachable after lexical checking. These are formation limits.
Sufficiency for each production and evaluation recursion remains to
prove. There is no installed cap. Widths 256 and 257 both pass.

## Controls

Use this directory's justfile. Run graphs with the reference install and
a fresh private output directory. Then use base and admit-source, each
with absolute paths for lane_lean.py, stock Lean 4.37.0, the merged
cd26ecc94 library and that output directory. The recipes reuse the
guarded probe from b1feas. Use freeze with the original OPS-96 root and
the output directory before and after verification.

Before adding this cut, the kernel disproved the expected rejection of
a decoded graph containing neg(int(−5)). The graph control changes just
the child of the export of −5. Raw.Reads.neg requires a nonnegative
child. [ScalarControls](ScalarControls.lean) retains that impossibility,
the old lexical success and the new rejection. Signed out-of-range
leaves also use deliberate graph mutations. The other boundary inputs
go through the actual parser. Unchanged Die Hard has charges
(4, 10, 9, 3, 30, 98). The kernel checks its eligibility. This cut has
no route to issue a certificate.
