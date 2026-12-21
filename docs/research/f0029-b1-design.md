# B1 design for executable scalar programs

**Decision requested at CP4.** Keep the F0029 evidence producer and prove a
new source reading for scalar programs. The first integration test is
[unchanged `die_hard`](../../spock/specs/die_hard.spock). The first
obstacle to an installed receipt is independent scope admission of its
two-argument helper. Resolve that before investing in packet proofs.

This is a proposal at `cd26ecc945029b9f5f5d86f511768581bd6c6051` for
[#602, option B](https://github.com/vrai-lang/vrai/issues/602#issuecomment-7900481572).
The decision supersedes the Boolean-only state restriction. It retains
the fault, short-circuit, choice, resource and generality obligations.
See [F0028](../F0028-translation-completeness-plan.md),
[F0029](../F0029-evidence-producing-elaboration.md) and the
[B0 contract](f0029-b0.md). No B1 implementation, activation or statement
approval follows from this design. Require Josh's B0 sign-off, completion
of the 27-candidate dependency analysis and an explicit implementation
decision first. Freeze the language, budgets and exclusion order below
before trying the construction.

## 1. Independent source contract

### Input and grammar

The input is an unresolved Surface graph and a selected name. Read the
file AST, model list, paths and source spans only. Replacing any lowering
outcomes in the graph must preserve classification, meaning and costs.
The judgment produces a unique reading with the original sites, field
indices, typed binders, call targets, bodies and request occurrences.
No checker table, trace, target term, scope admission, producer success or
runtime value occurs in that judgment.

The language is a disjoint union. For a grammar match on frozen
`SpecB0`, keep its reading, limits and route, including its first limit
failure. Otherwise use the following scalar rules. Prove the Boolean
embedding into the semantic rules below, with singleton results and no
faults. No old program has to fit the new cost model.

* One nonempty entry path, one file, the selected name as the sole listed
  model, one unbased inline model, one nonempty record, one inherent
  implementation and zero or more top-level pure functions. No other
  items, type parameters, derived members, bounds on declarations, traits
  or spec markers. Permit every permutation of items, members and fields.
  Use [B0's identifier and record-name tests](../../formal/experimental/f0029/B0Source.lean).
  Top-level names are distinct, as are field names, method names and
  formals within their own lists. Exclude `Some` and `None` as callable
  or variable names, and reserve `maps` and `one_of` as free function
  names. Internal names beginning with `#` are unspellable. Field labels
  have a separate namespace.
* The column sorts are Bool and Int. A field can also declare an inclusive
  range of two signed integer literals with lower ≤ upper. Its expression
  sort is Int. Every integer leaf and signed literal must be in
  [−2⁶³, 2⁶³−1]. A unary minus directly on a literal is allowed when
  both child and result fit. Inspect the actual AST, including the child
  of a negation. Exclude arbitrary unary arithmetic, Nat, fixed-width
  types, aliases and collections in this first profile.
* Exactly two distinct actions return the named record and take no
  explicit parameters. Init has no receiver and one complete, explicit
  record of matching scalar literals. Next has a by-value receiver and
  an action block. Every other method is a by-value, parameterless
  Boolean predicate. Check unused declarations too.
* A free function is receiver-free, monomorphic, with a list of distinctly
  named Bool or Int parameters, a scalar result and a pure block. Collect
  all signatures before reading bodies. Only positional calls to those
  functions are permitted. Check exact arity and argument sorts. The
  syntactic call graph must be acyclic, including calls in unused arms.
  Neither methods nor actions can be called. This admits forward references
  and nested pure calls. It gives no exception to [#608](f0029-continuation-order.md).
* Model entries are `init`, `next`, `invariants`, then optional `deadlock`.
  Use owner-qualified references to the selected actions and a nonempty
  sequence of predicates. Repetitions are significant. Deadlock is a
  literal Boolean or absent. Absence means enabled and has no written span.
  No other settings, effects, assumptions, inherited entries or options
  that change the model.

The following productions are closed under nesting. Sort-check **both**
branches and all operands, even when evaluation will skip one.

| Form | Formation and binding |
|---|---|
| Scalar leaf | A literal, the innermost local or parameter, or a named field of `self` where a receiver exists. Record values cannot be passed as scalars. |
| Operators | Boolean negation, conjunction and disjunction. Equality and inequality on equal sorts. Integer addition, subtraction, multiplication, division, remainder and the four order comparisons. No implicit Boolean/integer conversion. |
| Conditional and call | A Boolean guard selects one of two pure blocks with the same result sort. A call names a free function directly. Its body sees only its formals and local bindings. |
| Pure block | Zero or more unannotated single-name scalar lets followed by a scalar expression. A block may itself be a scalar expression. A new name is visible only after its initializer and within the remaining block. |
| Action block | Zero or more scalar lets or Boolean `require` statements in written order, then an action. Bindings are lexical, including across nested blocks. |
| Action | A record return, action block, two-arm conditional with Boolean guard, or a nonempty ordered `any` of actions without binders. |
| Record return | Use the record name or `Self`. Each written field occurs once, with a matching expression or a same-named scalar local as shorthand. Without a base cover all fields. With `..self` in next, inherit every omitted field. No other base. |

Distinguish an action tail from a scalar RHS by its enclosing production.
A let may shadow a scalar, including a formal. Resolve its RHS in the old
scope. Resolve a function designator in the signature table. Identify
each binding by declaration and occurrence, never by the last spelling
encountered in a traversal of the whole file. Carry all references with
their owner, expression and path spans, declaration span and list position.
Extend [B0's key groups](../../formal/experimental/f0029/B0Origin.lean)
to all written expressions, reference paths, reference expressions and
callable declarations respectively. Check uniqueness of (unit, lo, hi)
within each group. A path can share its expression's span. Visit a written
node once irrespective of call expansion. Use the identifier span for
shorthand, with no invented second source expression.

### Evaluation and observations

Define evaluation by structural recursion and decreasing call rank,
independently of both target evaluators. A state is a vector in declaration
order. An Int column holds **any** signed 64-bit integer, even when bounded.
A range violation must remain representable for diagnosis. Literal init
produces exactly one state without a step fault, even if a generated
predicate will be false there.

1. A scalar yields a value or a fault. Use mathematical arithmetic followed
   by a representability check at each operation. Divide towards zero.
   Remainder has the dividend's sign when nonzero. Zero divisors fault
   for both operations. MIN divided by −1 faults, MIN remainder −1 is
   zero. Evaluate strict operands and actuals left to right in the caller.
   Evaluate each actual once, even for an unused parameter, then install
   formals together in a fresh frame. A failing let or actual faults.
   Conjunction skips its right operand on false, disjunction on true.
   A conditional evaluates exactly the selected arm after a successful guard.
2. Return an ordered list of candidate states and a fault bit from an
   action. False `require` gives (empty, false) and skips its continuation.
   A failing guard, evaluated binding or return gives (empty, true).
   A successful return gives (singleton, false). Read all explicit RHSs
   in written order from the same pre-state and local environment, fill
   omitted columns from that state and pack in **declaration** order.
   No write is visible to another RHS.
3. For `any`, evaluate every arm in its incoming environment, concatenate
   lists in written order and OR the fault bits. A fault beside a success
   preserves both observations. Keep duplicates and self-loops. Only the
   reachability projection can discard duplicate edges. Reachability is
   the least closure of init under candidate membership, including edges
   whose siblings fault. It does not stop at a failed predicate.
4. For each bounded field retain its field index, name, bound ordinal
   (zero here) and type span. If any exist, physical slot 0 is the
   conjunction of all membership tests. Set δ to one in that case and
   zero otherwise. Append every requested predicate in source order with
   verdict holds, fails or faults. For list index i keep model entry 2,
   occurrence i, request position i, both written spans and the resolved
   declaration. Its physical slot is **δ + i**. The generated check is
   never an extra IR invariant request. Keep the exact deadlock entry
   separately from its effective Boolean.
5. Diagnose step fault first, then the lowest faulting slot, then the
   lowest false slot, then enabled deadlock if the candidate list is
   empty. A self-loop is a candidate. Safe means no diagnosis at every
   reachable state. Separately compute the engine order, first failing
   or faulting slot in physical order, then step fault, then deadlock.
   The orders agree on absence of failure. They can disagree on its name.
   For example, an early false predicate can mask a later arithmetic fault.
   Require both orders to name a reported failure on the actual final row.
   Keep the raw observations when they disagree and withhold the receipt.

This is the fault granularity of [SemSystem](../../formal/experimental/semantics/SemSystem.lean),
[SemEngine](../../formal/experimental/semantics/SemEngine.lean) and
[Finite.diagnose](../../formal/experimental/f0029/FiniteVerdict.lean).
The correspondence compares the fault bit and each slot's verdict.
It makes no claim about identical error strings or the first scalar
subexpression to fault. Prove that strict operand reversal and record
permutation preserve this observation for pure expressions. If a richer
diagnostic is required, stop before reusing those rewrites. Exhausted
evaluation fuel is a gap, never a program fault or a disabled branch.

### Inclusive resource profile and first refusal

The scalar profile below is proposed for review. Numbers are source
limits, with fuel adequacy still to prove. Count in mathematical naturals.
For a body tree use one node per block, statement, operator, choice, call,
record, written field and leaf. A field read includes its receiver. A
call includes a designator leaf and each argument. A record includes
its base if written and one child expression per written field, including
a local leaf for shorthand. A block has its statements and tail as
children. An if has the guard and both blocks. Count a block expression
as its block, and a path as one leaf. Parentheses and spans cost zero.
Use the same convention for endpoint and model-setting expressions.

Let H be height, one plus maximum child height, with an empty maximum of
zero. For H⁺ and N⁺ (node count) add the callee's body as one further
child at **every** call, recursively. Count every body as a root as well,
including unused helpers. Use acyclic dynamic programming with repeated
edges charged repeatedly. No expansion into a target term is needed.
A is the maximum number of action nodes on a path from a next or init
tail, counting action blocks, conditionals, choices and record returns.
Exclude the outer method block from A. Each root starts fresh except
where a sum is specified.

| Charge in refusal order | Inclusive limit | Boundary checks in isolation |
|---|---:|---|
| Field count plus 2 | 1,000 | 998 and 999 fields |
| Sum of (upper − lower + 1) over bounded fields | 4,096 | 4,096 and 4,097 values, including a split across fields |
| H per body, endpoint or model setting, for resolver and inspection | 240 | 240 and 241 |
| A per action | 128 | 128 and 129 nested action nodes |
| 2H⁺ + 12 per body for source evaluation | 512 | expanded heights 250 and 251 via calls |
| Sum of N⁺ over all body roots | 65,536 | 65,536 and 65,537, including repeated calls |
| Installed only, H + 4 on each unexpanded root above | 127 | raw heights 123 and 124 |
| Installed only, maximum written offset and request index | 2³²−1 | maximum and maximum plus one on an offset |

Use the first six for the language and all eight for installed eligibility.
Test both sides of every boundary and the first failing limit in
combinations. Reach a deep-tree boundary under the language profile
even if the installed envelope is smaller. The width cap bounds tuple
construction. The interval charge matters because
[`makeRangeSet`](../../formal/TypedTLA/TypedTLA/Eval.lean) materializes
the interval. Also prove the constant costs for scalar type inspection
and signed bounds (at most two literal nodes), and the safety of the
margins against `visit 256`, `walk 128`, `recordGap 256`, `run 512`,
`eval 512` and the installed scope traversal. Check block wrappers and
helper entry on each recursive edge. If any inequality fails, report
the smallest constructor and budget counterexample for reassessment.
Neither search cardinality nor time, memory, kernel heartbeats, packet
bytes or the differential translator's fuel defines this language.

For the scalar branch generate a test catalog from the original syntax.
Order by the following phases, then by written order within each phase.
Visit node tests before child tests. Attach the offending span, or the
graph boundary for missing file-level input, and a structural path of
item, member, child and list indices to disambiguate ties.

1. Entry, item shapes and selection, names, field types and literal
   bounds, method and free signatures, setting shapes and references.
2. Check init, next, remaining methods then free bodies with all
   signatures in scope. Check field keys for membership and duplicates
   in written order, then missing keys in declaration order, then RHSs.
   Diagnose missing callee, arity, binder, sort or form at the first
   corresponding use. Traverse the free-function graph from each
   declaration in file order and reject the first DFS back edge in
   source call order. Include unreachable syntax.
3. Check key groups in the stated order, taking the earliest key with a
   later duplicate. Then check the resource rows top to bottom. Attribute
   sums to the first contributor crossing the bound. Return resource,
   required amount and limit. Use the enclosing declaration for width.

Require an inductive judgment and an independent executable interpreter.
A first refusal is a failing test with every earlier test successful.
Prove uniqueness, totality, and that the actual returned reason equals
it. Test multiple defects, two colliding sites and an exhausted unused
body. A B0 grammar mismatch is internal dispatch, never a reported scalar
refusal. The public route may consider recording only on a final grammar
exclusion. Once eligible, any ordinary rejection, exceeded budget,
unproved step or evidence failure is terminal for that run.

## 2. The universal claim and the issuance boundary

Quantify over **all** graphs g, selected names m and both fixed profiles
p. Let S(g,m,q) be the independent reading above, W(p,q) its bounds and
O(g,m) success of `Surface.Check.checkModel g m false`. For one executable
elaborator E and every input require all of the following.

* Classification returns q iff S ∧ W. For every reason r, E returns
  excluded(r) iff r is the unique first exclusion. For an eligible input
  E returns rejected iff O fails.
* S ∧ W implies existence of a structurally derived `Machine.Checked g m`
  produced by **the actual** `Machine.produce g m`. The derivation
  identifies every origin, binder, helper, column and request, constructs
  the evidence for unused bodies too and determines a unique produced
  result. Prove this stronger construction separately from O.
* S ∧ W ∧ O implies E returns success(q,c) with precisely that checked
  result c. Conversely any success entails S, W, O, the production
  equality and all observations below. There is no premise about the
  existence of a schedule, a recorded checker pass, a lowering, a
  successful source load, fault freedom, a packet or a verifier answer.
  Ordinary-checker completeness (S ∧ W implies O) is a separate question.
* Establish injective encodings into the source record and the core
  product (one column uses the scalar directly). Prove exact singleton
  initialization, successful independent load, `Finite.ready`, core
  typing and the exact retained inventory. For **every** shaped state,
  including out-of-bound values, the independent step list mapped by
  either encoding equals that evaluator's raw list, with equal fault
  bits. Every physical predicate verdict agrees by index. Prove scalar
  agreement for arbitrary related local environments, including faults,
  and exclude gaps under W.
* Prove both directions of reachable-state and finite-path correspondence.
  Induct forward on source paths and backwards on target reachability
  using the exact initial list and step equality to recover preimages.
  Use first-occurrence deduplication only for the source successor
  relation. Prove preservation and reflection of diagnoses and
  **Safe(q) iff SourceSem.Safe(g,m) iff Pipeline.Safe(c.model)**, with
  the plain-model bridge to SafeC. Prove failure identity under the
  two-order check separately. No theorem here equates VM enumeration
  order or Rust's first diagnostic to the whole source observation.

For B0 dispatch reuse its own construction and safety results through
a conservative embedding. Keep legacy comparisons downstream. In
particular [B0Guarantee](../../formal/experimental/f0029/B0Guarantee.lean)
mentions recording, while [B0V1Translation](../../formal/experimental/f0029/B0V1Translation.lean)
is the source-provider precedent. The new proof must connect structural
construction **and** bidirectional evaluation without importing the
recording comparison.

A separate proposed `vrai.b1-source/1` statement is conditional on
checked packet evidence. Require `Run.verified` to establish the actual
decoded invocation, contract, graph, executed program, lowering against
c.model, row projection, independent scope binding and source verdict.
It must export `Outcome.Agrees` for both outcomes, including a cover
whose predicates all hold. Source consumers must recover that fact and
the verdict without a successful-translation hypothesis. Keep the exact
source and invocation identity, nonce and packet-byte binding. No theorem
promises search termination or that every eligible source yields a receipt.

* For safety require an initialized, nonempty, duplicate-free, correctly
  counted cover containing the starts, closed under every successor,
  with no fault, false slot or enabled deadlock. Prove safety through the
  existing IR, core and independent source checks.
* For a named violation require the particular ordered nonempty replay
  from init, clean prefixes, real edges, a typed final state, defined
  expansion and predicates, and the first failing requested occurrence
  at its exact physical slot. Validate both the forward IR/source rows
  and the reversed core witness. Do not assert that later requests pass.
* Preserve generated failures, deadlocks and arithmetic faults in the
  universal semantics. The [packet answer](../../formal/experimental/f0029/RustSearchPacket.lean)
  currently carries only closure and named invariant. Withhold a receipt
  for every other outcome and distinguish the observed failure, unsupported
  claim, exhaustion and bad evidence. A future positive claim for any
  other failure needs its own packet and statement review. Checking
  deadlock remains mandatory even on a safety cover.
