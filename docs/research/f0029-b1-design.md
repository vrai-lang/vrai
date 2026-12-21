# B1 design for executable scalar programs

**CP8 design handoff for #602.** Keep the F0029 evidence producer and
prove a new source reading for scalar programs. The first integration test is
[unchanged `die_hard`](../../spock/specs/die_hard.spock). The strict
parent at the B0 pin refuses its enabled deadlock policy. Independent scope
admission also rejects its two-argument helper. Resolve both before
investing in packet proofs. The first positive target is a named
violation at occurrence 0, physical slot 1, with both range checks in
slot 0. Require a separate safe program.

**Decisions before construction**

* Review the grammar, inclusive costs and refusal priority in section 1
  against the universal claim in section 2. Start with the diagnostic
  checks in section 5 on the exact bytes in section 3 after authorization.
* Agree with the scope and transport owners on a separate admission
  profile, a disjoint transport version and one shared validator. Both
  historical revisions use the same reply name for different claims.
  Section 4 gives the alignment obligations and proof reuse matrix.
* Start with two feasibility checkpoints. Section 5 proposes 32 in all,
  with a structural result by checkpoint 20. Budget 4,050–7,250
  handwritten Lean lines for the language and 1,520–3,180 for installed
  integration. Measure actual use of the 44 proposed direct references.
  Agree on the independent holdout in section 6 before implementation.
  No challenge cases are supplied here.

This is a proposal at `cd26ecc945029b9f5f5d86f511768581bd6c6051` for
the Dec 21 option B decision on #602 (comment 7900481572).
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
   reachable state. Separately compute the per-state `engineDiagnose`
   from the first failing or faulting slot in physical order, followed
   by step fault, then deadlock. On a gap-free state the two rules agree
   on absence of failure. They can disagree on its name. An early false
   predicate can mask a later arithmetic fault. Require both local rules
   to name the reported failure on the actual final row. Keep the raw
   observations when they disagree and withhold the receipt.

This is the fault granularity of [SemSystem](../../formal/experimental/semantics/SemSystem.lean),
[SemEngine](../../formal/experimental/semantics/SemEngine.lean) and
[Finite.diagnose](../../formal/experimental/f0029/FiniteVerdict.lean).
The correspondence compares the fault bit and each slot's verdict.
It makes no claim about identical error strings or the first scalar
subexpression to fault. Prove that strict operand reversal and record
permutation preserve this observation for pure expressions. If a richer
diagnostic is required, stop before reusing those rewrites. Exhausted
evaluation fuel is a gap, never a program fault or a disabled branch.

### Which observations justify which conclusions

Write the step summary as (successful candidates in arm order, any
step fault). It is a projection of all independent arm outcomes before
an observer stops. It discards the number, kind, site and position of
faults. Both `[yield v, fault]` and `[fault, yield v]` project to
`([v], true)`. A streaming observer can check v and report a false invariant
in the first case and report a fault without checking v in the second.
A stopped VM log cannot in general reconstruct the full summary.

| Evidence | Permitted conclusion |
|---|---|
| Equal starts plus the step summary, full physical verdict vector and effective policy at every related state | Preserve candidate order and multiplicity, abstract reachability, failure absence and safety. Recover the two local diagnoses from those data. The separate action laws distinguish disabled, faulting and successful branches before combination. |
| Also a checked cover satisfying section 2, or a captured path with clean prefix expansions, exact slots and both final-row checks | Establish safety by closure. For a violation, exhibit a reachable row with every predicate defined and the reported occurrence at the first false slot **on that row**. Tie the witness to the observed result. This proves neither earliest discovery nor absence of another failing path. |
| Ordered evaluator events with fault sites, kinds and consumer actions | Needed for the first fault, its position, which successes were emitted before it, or whether a successor check beats a later sibling fault. To identify the first result of a whole search also prove scheduling, visited-state filtering, stopping and tie-breaking for the executed configuration. |

If a parent yields a failing successor and later faults, the parent's
expansion contains an error. A trace through that edge fails source
replay even if the engine stopped at the child. [IR replay](../../formal/experimental/f0029/RustSearchIR.lean#L64-L76)
also requires a complete successful expansion of every prefix state.
Record the observed outcome and withhold issuance.
In particular `engine_none_iff` compares two functions of **one** state.
It supplies no simulation of Rust. The independent classifier's first
exclusion is a separate, fully ordered syntax judgment.

**Regression boundary from #608.** The ordered comparison at
`141b63ede`, recorded on #608, matched both flat controls (`poszx` and
`zx`) where the collected-successor reading had disagreed. Eight of
fourteen nested cases matched. Of the other six, two changed which
fault was named, two changed the emitted count and two changed an
invariant violation into overflow. In those cases Lean collected
callee outcomes before running a continuation that Rust could run
immediately. Retain all sixteen observations on their original pin.
Keep the executed-IR bind refusal for both verdicts even if a later
comparison passes. Removing a bind cannot prove event order for flat
choice either.

A stronger claim needs a separate refinement. Specify success, fault
and predicate-check events with arm paths, yielded states, sites,
physical indices and outcomes. Show by induction that the full
independent event sequence projects to the summary. Separately relate
the consumed prefix to execution, visiting a yielded state's checks
before resuming its parent, stopping at the first decisive event.
For binds a continuation would have to run on each yield before the
next callee outcome. Revalidate operand order, actual staging, field
order and doubled guard evaluation. A fault bit cannot justify those
rewrites at event granularity. Require an explicit proof or continued
refusal for any claim depending on this order. No ordered-event
refinement is assumed or budgeted in section 5.

### Inclusive resource profile and first refusal

The scalar profile below is proposed for review. Numbers are source
limits, with fuel adequacy still to prove. Count in mathematical naturals.
For a body tree use one node per block, statement, operator, choice, call,
record, written field and leaf. A field read includes its receiver. A
call includes a designator leaf and each argument. A record includes
its base if written and one child expression per written field, including
a local leaf for shorthand. A block has its statements and tail as
children. An if has the guard and both blocks. Count a block expression
as its block, a sequence as one node with each element as a child,
and a path as one leaf. Parentheses and spans cost zero.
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

For installed depth D take the maximum **concrete syntax** height over
each method or function body, signature type, field type and model
setting. Start at one for a leaf. Add one for each enclosing expression,
block, statement, argument wrapper or type. A block used as an expression
counts both nodes. A written field adds no wrapper here, and shorthand
has no expression child. Do not expand calls. Prove this charge covers
every [scope traversal](../../formal/experimental/scope/ScopeSyntax.lean).
A fixed additive margin on H would miss repeated argument wrappers.

| Charge in refusal order | Inclusive limit | Boundary checks in isolation |
|---|---:|---|
| Field count plus 2 | 1,000 | 998 and 999 fields |
| Sum of (upper − lower + 1) over bounded fields | 4,096 | 4,096 and 4,097 values, including a split across fields |
| H per body, endpoint or model setting, for resolver and inspection | 240 | 240 and 241 |
| A per action | 128 | 128 and 129 nested action nodes |
| 2H⁺ + 12 per body for source evaluation | 512 | expanded heights 250 and 251 via calls |
| Sum of N⁺ over all body roots | 65,536 | 65,536 and 65,537, including repeated calls |
| Installed only, D | 127 | concrete heights 127 and 128, including nested actuals |
| Installed only, maximum of written offsets, request indices and physical slots | 2³²−1 | maximum and maximum plus one on an offset and on δ + i |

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
  relation. Prove preservation and reflection of per-state diagnoses and
  **Safe(q) iff SourceSem.Safe(g,m) iff Pipeline.Safe(c.model)**, with
  the plain-model bridge to SafeC. Prove agreement on the reported
  final row separately, conditional on both local checks. VM event
  order and search-wide first failure are outside this theorem.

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
  at its exact physical slot on the final row. Validate both the forward
  IR/source rows and the reversed core witness. Do not assert that
  later requests pass or that the trace was discovered first.
* Preserve generated failures, deadlocks and arithmetic faults in the
  universal semantics. The [packet answer](../../formal/experimental/f0029/RustSearchPacket.lean)
  currently carries only closure and named invariant. Withhold a receipt
  for every other outcome and distinguish the observed failure, unsupported
  claim, exhaustion and bad evidence. A future positive claim for any
  other failure needs its own packet and statement review. Checking
  deadlock remains mandatory even on a safety cover.

## 3. Trace of the first unchanged input

Use [the original 1,209 bytes](../../spock/specs/die_hard.spock) and model
`die_hard`, SHA256
`6538cac8140ca5a99eb225a1aac9dc9526860570fcf912db02e4b9f5b4cbb8d7`.
Offsets below are zero-based half-open byte slices of this text. They
are cross-checks for a future export, never replacements for the actual
AST and IR sites. All results in this section are static predictions,
arithmetic checks or existing repository evidence. No B1 binary was run.

| Source | What the general proof must derive |
|---|---|
| Lines 5–8 | The ordered fields are big at index 0 and small at 1. The core layout is a pair of Ints. Type spans [287,292) and [305,310) generate two identities, each at local bound ordinal 0, and **one** predicate `0 ≤ big ≤ 5 ∧ 0 ≤ small ≤ 3`. No range aliases or constants. |
| Lines 10–12 | Resolve the unique pure declaration `min` [315,378) by name, two positional Int formals and Int result. Rank zero. Under the formal environment, strict less-than selects m or n, choosing n on equality. The comparison prevents the whole if from taking the raw-literal shortcut. Prove the ordinary select case. |
| Lines 15–17, 43 | Resolve `State::init` [1132,1143) to the action [397,462). Both literal writes are in range. Empty constants and assumptions load, init gives exactly (0,0) and no fault, so the ready check has a nonempty start. |
| Lines 19–34, 44 | Resolve `State::next` [1156,1167) to [468,990). Check each arm under the same incoming receiver. Pack six ordered results via five binary choices. There is no action call in either let. |
| Lines 26 and 30 | Both call sites [703,732) and [859,888) resolve to the same declaration. Evaluate the sum and capacity in the caller, bind both staged actuals, then bind the result to the arm-local name. Shorthand reads that local. The same spelling after `self.` still reads the old field. The two scopes end separately. |
| Lines 36–38, 45 | Resolve `State::not_solved` [1187,1204) to [996,1053). Retain one request at entry 2, occurrence and position 0, physical slot 1. Its body negates equality of the old big field and 4. Request key site uses the declaration. Keep the written occurrence independently. |
| Lines 42–46 | `Frame.Tail.named` with no explicit policy. The source binding must say absent, the frame, IR and core must enable deadlock. All six arms return on every in-range state, including self-loops. No fairness, constraints, assumptions, terminal or hidden requests. |

With b and s the incoming amounts, the expected raw step is the following
list in order. Arm numbers here start at one.

| Arm | Construction | Returned (big, small) |
|---:|---|---|
| 1 | Spread, fill small | (b, 3) |
| 2 | Spread, fill big | (5, s) |
| 3 | Spread, empty small | (b, 0) |
| 4 | Spread, empty big | (0, s) |
| 5 | Local B = min(b + s, 5) | (B, s − (B − b)) |
| 6 | Local S = min(b + s, 3) | (b − (S − s), S) |

For in-range inputs, b + s lies in [0,8], B − b in [0,s] and S − s in
[0,b]. Both pours preserve the sum. Every intermediate result fits and
both output columns stay within their own bounds. There is no division,
false guard or arithmetic fault on this witness. The general theorem
still covers overflow, including a failing sum on an arbitrary shaped
input. Independent arithmetic over 6 × 4 inputs gives 144 ordered results,
122 distinct directed pairs and 38 self-loop occurrences. At (0,0) the
list is (0,3), (5,0), then four copies of (0,0). A set-only comparison
would miss three of those copies. The 24 inputs exhaust the declared
box. Reachability is a separate property.

The [checked-in ordinary CLI golden](../../spock/crates/spock/tests/golden/invariant.json)
reports engine exit 12, 73 generated, 14 distinct and seven trace states.
The edges use arms **2, 6, 3, 6, 2, 6** in order.

> (0,0) → (5,0) → (2,3) → (2,0) → (0,2) → (5,2) → (4,3)

All six prefixes satisfy both slots. The last state satisfies slot 0
and fails slot 1. Its expansion is defined, both local diagnostic orders name
the same invariant, and the observed path can be replayed without adding
stutters. The desired strict result is `certified_violation`, exit 1,
with seven trace states under the new contract. Bind the actual captured
rows even if a future search picks a different valid path. Count those
rows separately from the whole search. A previous
[lowering baseline](../../ci/lowercheck_proved.txt) and the historical
#405 experiment supply
regression targets only. Neither establishes equality with the structurally
produced B1 core. As separate public controls, reverse the field
declarations and repeat all 144 comparisons modulo the permutation.
Erase each resolved helper link independently and require rejection.
Keep these controls out of the unchanged corpus count.

**Cost worksheet.** The method blocks have raw sizes 6 (init), 60 (next)
and 5 (predicate). The free body costs 9. Next contributes one block,
one choice, four 4-node returns and two 21-node blocks. Each such block
has one let with an 8-node call and an 11-node return. The extra body
at each of the two calls raises next to 78 and the total from 80 to 98.
Maximum H and H⁺ are both 9. The longer path through the nested
subtractions already reaches that height. A is 3. The ordered charges
are **4, 10, 9, 3, 30, 98, 10** and a final offset/index at most 1,209.
The D path visits the outer block, choice, block expression, block,
let, call, argument, addition, field and receiver.
Verify against the exported raw nodes before freezing the profile,
especially block representation and any synthetic shorthand nodes.

### Independent execution evidence and version boundaries

Integration CP3 at `a887ec7da` documents both installations in
`docs/research/f0029-die-hard-readiness.md`. Its ordinary Rust runs on
the same source blob reproduced the seven states above, engine exit 12
and 14 distinct states. The executed actions contained zero binds. The
export and IR identify occurrence 0 and the two range sites sharing
slot 0, hence the named failure at physical slot 1. Both strict probes
stopped before staging. Packet-bound #608 eligibility and kernel replay
remain open.

| Revision | First strict refusal | Independent remaining gates |
|---|---|---|
| B0 `cd26ecc94` | Exit 150 before search because deadlock checking is enabled. | The two-check inventory and [B0 packet alignment](../../formal/experimental/f0029/B0V1Packet.lean#L27-L44) exclude this policy. B0 also assumes no generated prefix. |
| Deadlock predecessor `a4f723405` | Exit 15 after retaining engine exit 12 and the trace. | At `a8dd87b00`, the same parent guard in `certified_strict/search.rs` lines 82–103 withholds enabled named violations before staging. This later pin was inspected only. Its Rust packet arm, wire schema, Lean decoder, `Observed` and proof selection each independently exclude this combination. |

For a future B1 transport require the enabled inventory in order,
initialization, type checks and deadlock, together with engine exit 12,
the exact origin, a named nonempty trace and an empty cover for this
answer. At (4,3) arm 4 still returns (0,3). Keep the deadlock failure
answer reserved for exit 11. Gate enabled named replay on a reviewed
structural profile without a model allowlist. Bind the installation,
transport version, answer kind and issuing contract separately. The
two pins use `vrai.rust-search-claim/2` differently. The [B0 checker](../../spock/crates/spock/src/certified_strict/search/checker.rs#L119-L138)
authenticates the provider. At `a8dd87b00` the checker selects that
schema for a deadlock result and uses `vrai.rust-search-claim/1` for
closure and named failure. Reject cross-pin substitution even when the
version strings match.

### Installed obstacles in execution order at the B0 base

1. [Strict input](../../spock/crates/spock/src/certified_strict/search/input.rs#L147-L185)
   rejects `m.deadlock` before dispatch. It builds a fixed two-element
   mandatory inventory. [Observed and decode](../../formal/experimental/f0029/RustSearchPacket.lean#L105-L130)
   also hard-code that list. For an isolated B1 installation derive the
   exact mandatory sequence from the parent-rebuilt IR, include deadlock
   iff enabled after initialization and type checks, and verify it against
   the decoded program and independently loaded source policy. Keep the
   existing invariant-only restrictions on other settings. Pin the
   transport revision with the two-sided decoder and keep old packets
   and old contract selection unchanged. Do not edit the input to add
   `deadlock = false`.
2. Before selection and again at issuance, enforce
   [continuationFree](../../formal/experimental/certified/CertifiedRun/Order.lean)
   over all executed actions. Expect pure `min` calls under value lets,
   as distinguished by [step lowering](../../spock/crates/spock_types/src/lower.rs#L6750-L6792).
   Inspect the captured IR, recompute derived actions and match the VM
   event, parent lowering and packet hashes. A single action bind,
   including in a disabled arm, blocks either verdict. No provider retry.
3. The shared [scope classifier](../../formal/experimental/scope/ScopeClassify.lean)
   has three independent problems for this input. At lines 392–410,
   `FnItem.closed` requires zero parameters and a Bool result, so expect
   the rank-6 declaration refusal for `min` before expression refusals.
   At lines 555–563 a one-segment call must name a constructor. At lines
   111–184 and 542–551, `kindOf` cannot recover the free result, so
   `envOf` loses the let's Int kind and subtraction can fail admission.
   Also `independentRecord` handles just three Boolean-only items. It
   cannot justify arbitrary scalar item permutations.
4. Use a separately reviewed scalar scope profile in the shared classifier.
   Collect unique free signatures, verify arity and the acyclic call
   relation, carry lexical kinds through statement tails and branches,
   and justify item-order independence for exactly the new declaration
   shapes. Use the same site traversal, inventory, first-refusal logic,
   binding and receipt checks. Prove admission for eligible installed
   readings and valid strict options, plus noninterference for existing
   profiles. Keep all old classifier refusals on their own profiles.
   A signed scope change requires owner review. No bypass of `admitEngine`
   or suppression of the subtraction check is acceptable.
5. [Ordinary checking](../../formal/experimental/f0029/B0V1Kernel.lean#L29-L36)
   uses `noCalls` with an empty reference map. `addRef` records callees
   inside bodies. Do not assume emptiness with `min`. Reduce the real
   [recursion pass](../../formal/Surface/Surface/Check/Model.lean#L1302-L1322)
   or prove an acyclic, fuel-sufficient worklist lemma for the actual
   reference lists, including duplicate calls. Retain the ordinary
   acceptance fact for each packet.
6. Compare the lifted executed model with the actual produced model via
   [checkLowering](../../formal/Pipeline/Pipeline/Lowering/Check.lean).
   Inspect generated range grouping, staged call lets, expanded spread
   projections, choice association and deadlock separately on mismatch.
   A successful comparison transfers IR safety in one direction. Require
   independent source replay and core replay for a violation.
7. Replace the B0-specific `!deadlock`, zero-generated and equal-index
   tests in alignment, layout, matching and verdict. Require the exact
   prefix δ on both sides of [reply acceptance](../../spock/crates/spock/src/certified_strict/search/acceptance.rs#L76-L100).
   Derive it from the state declaration and check it against the typed
   IR and loaded frame. Merely allowing either offset on a given packet
   loses identity. Preserve `Binding.reads`, `Outcome.Agrees` and the
   stopped status of unrelated requests and mandatory checks on failure.
   A valid claim must pass a second packet read in
   [Run.verified](../../formal/experimental/f0029/RustSearchVerify.lean).

### Next investigation

[Two-phase handshake](../../spock/specs/two_phase_handshake.spock) adds
unbounded-declaration Int fields, complementary guards, remainder,
a predicate with literal-set membership and calls to two actions.
Its arithmetic and local updates belong to this design. The calls and
set membership are outside the first profile. Inspect the **unchanged**
lowering for a bind under #608 before proposing expansion. An identity
continuation still counts. Record each blocker separately and require a
new decision on membership and call order. Do not count this model as
the needed safety result in advance.

## 4. Proof reuse at the base

The proposed scalar path preserves the entire frozen B0 branch. This
matrix specifies what the scalar issuer itself can call. It covers all
79 `B0*.lean` modules in [F0029](../../formal/experimental/f0029) at
`cd26ecc94`. The file groups below are disjoint. Restore the `B0` prefix
and `.lean` suffix to read a filename.

| Modules | Count | Default disposition for B1 |
|---|---:|---|
| Admission Bounds Catalog Expressions Language Origin Source | 7 | Generalize the syntax judgments and interpreter. Replace the Boolean data model and budget formulas. |
| Actions Assignments Declarations Evidence Facts Frame Input Layout Projection Requests Resolve Schedule | 12 | Generalize the proof interfaces. Replace the fixed plan and singleton action representation. |
| Order | 1 | Generalize scope compatibility separately from construction. |
| V1Kernel V1Packet V1Plain V1Source V1Statement V1Translation V1Reading V1Route V1Select | 9 | Generalize the provider and its projections. Replace the contract, route decision, layout, and empty-reference argument. |
| Core Inspect Safety SemExpr SemFrame SemLoad SemRequests SemWrites Complete | 9 | Reprove the relevant laws in a clean dependency closure. Their existing imports preclude direct use. |
| Assembly Bindings BodyBlock BodyExpr BodyForms BodyLoop BodyModel BodyPass BodyWrites Callables Claims Elaborate Front Guarantee Local Marks Record Reserve Retention Signatures State Tables TrActions TrBool TrEntry TrField TrWrites TypeOk Types V1Differential | 30 | Leave in Boolean preservation or recording comparison only. No scalar issuer import. |
| Controls EvidenceControls Fixture V1Audit V1CopyControl V1Inventory V1InventoryControls V1LegacyControl V1PacketControls V1Probe V1Review | 11 | Keep the original controls out of the theorem. Run the inspection tools externally on new roots and regenerate controls and reviews. |

### Unchanged B0 declarations selected for direct use

The **scalar** branch targets 44 direct references across 18 modules,
including 17 theorems. Count constructors under their parent types.
This count excludes dispatch and external tooling. All other B0 names
stay with their old callers or guide new proofs. A module import alone
earns no reuse credit. Verify actual calls and the absence of forbidden
dependencies in the compiled proofs after implementation.

| Module | Direct references | Required interface |
|---|---|---|
| B0Language | `Source`, `Reference`, `Decl`, `Request`, `Occurrence`, `position`, `position_name`, `position_get` | Embed the original file and method references. Store free signatures separately. Index each request by the predicate count and use distinct names for lookup. |
| B0Expressions | `spanOf` | Extract the written expression span. |
| B0Source | `identifier`, `namedType` | Reuse the spelling and bare-type tests. Check the additional exclusions separately. |
| B0Origin | `key`, `collision`, `collision_iff` | Use within one file and key group after enumerating the scalar sites. |
| B0Facts | `Across`, `Across.all`, `legal` | Pointwise list relations and the no-internal-name fact. |
| B0Frame | `Reference.framed` | Preserve both path and expression spans. |
| B0Actions | `kind_eq`, `unique_member` | Recover kind equality and the unique member for a distinct key. |
| B0Schedule | `yield_step` | Reduce an already successful loop iteration. Progress is a separate proof. |
| B0Evidence | `Across.atIndex` | Recover a pointwise witness at each index, including duplicate requests. |
| B0Projection | `selectColumn`, `project_get` | Position in a nonempty product, independent of column sort. |
| B0Assignments | `Fields`, `pack_exists`, `gatherFields` | Preserve the optional RHS. Supply a result for every field in declaration order and positive width for packing. |
| B0Layout | `Source.fs`, `type_bare`, `bool_column`, `mapM_as` | Use `bool_column` for Bool with no named range aliases. Anonymous bounded fields require their own proof. |
| B0Input | `roots` | Filter only resolved methods for nullary Boolean predicates. Keep free functions separate. |
| B0V1Translation | `ordinary` | Exactly non-recording ordinary acceptance. |
| B0V1Plain | `plainB`, `plainB_iff` | Convert the actual Boolean checker result to the ordinary premise. |
| B0V1Statement | `RequestSite`, `Summary`, `site`, `written` | Keep occurrence, declaration site, written site, slot and length distinct. |
| B0V1Source | `unsafe_of_replay` | Any independent source replay refutes safety. Use in the proof layer only. |
| B0V1Packet | `sites`, `summary`, `actionAt`, `project` | Preserve the normalized `Packet`, `Result` and `Binding` types. Recheck the two selected action sites and project the original rows. |

The Boolean dispatch itself keeps `B0Admission.classify` (module and
local name), `B0V1Route.route`, `selectsSource` and `exhausted`. Only
the old grammar-exclusion result opens scalar classification. Preserve
the old recording route after a final grammar exclusion. Prove that the
combined selector respects these cases. Do not execute the old recording
provider on the way to the scalar classifier. Outside issuance retain
`B0V1Inventory.constants`, `imports` and `requireClean` for the two
dependency bans. They do not detect a copied body on their own.

### Generalize or replace

Generalization means proving a new statement over the larger indices,
keeping the original theorem available. Replacement means the old
conclusion or data type cannot express a permitted observation. The
following identifiers are precedents, never additional input premises.

| Interface at the pin | Decision and exact new obligation |
|---|---|
| B0Language `Term`, `State`, `Program`, `eval`, `advance`, `observations`. B0Safety `tick`, `Always` | Replace with sort-indexed values, lexical environments, faults, ordered candidate lists and path closure. Generalize `simultaneous` to every successful return and `observations_length` to the prefix plus the written count. |
| B0Catalog `Rules`, B0Source `tabulate_get`, B0Facts `mapped`, B0Origin `keyGroups`, B0Bounds `enforce_iff` | Replace Boolean causes and charges. Generalize the interpreter correctness and indexed lookup lemmas. `Rules` fixes its reason type even when its result is polymorphic. Use the generic first-refusal catalog. |
| B0Admission `classify_ok`, `classify_excluded`, `exclusion`, `reading_unique`, `classify_independent` | Prove both directions, uniqueness and independence for the union including dispatch priority, precise costs and sites. |
| B0Declarations `Items`, `declared`. B0Frame `Declared.frame`. B0Order `declaration_pass`. B0Input `Declared.inventory`, `resolve_input` | Replace the six three-item cases and empty globals. Generalize filter, unique lookup and frame equations to arbitrary interleavings, anonymous range origins and both tail shapes. |
| B0Layout `Declared.env`, `Declared.noBounds`. B0Projection `shape`, `columnValue`, `LayoutFor.lookup`. B0Core `select_eval`, `packed_eval` | Generalize typed lookup and projection to mixed vectors. Replace absence of bounds by exact conjunction membership, including the empty and singleton cases. |
| B0Resolve `Represents.value`, `Reads.hint`, `Reads.resolve`. B0Core `Represents.evaluates` | Generalize by lexical context, result sort, call rank and every compatible expected sort including absent, formal, destination and sibling hints. Compare successes and faults. |
| B0Assignments `Writes`, `pack_values`, `resolve_record`. B0Actions `run_action`. B0Schedule `schedule` | Replace full explicit writes and a single `give` by field partition and a typed step tree. Generalize the schedule to pending globals, resolved methods and action roots. |
| B0Requests `method_evidence`, `request_terms`, `request_evidence`. B0Evidence `OriginAgreement`, `RequestAgreement`, `build_checked`, `source_has_checked`, `produce_complete_of_source` | Generalize the per-occurrence relation, global evidence and the ten derivation fields below. Replace `src.index i = i` with exact physical indexing. |
| B0Inspect `Reads.inspect`, B0SemFrame `source_frame`, B0SemRequests `sem_requests`, B0SemExpr `Reads.source_eval`, B0SemWrites `source_action`, B0SemLoad `source_load` | Generalize inspection, frames, evaluation, ordered writes, defaults and load, proving fuel sufficiency. Replace `no_generated`. These files reach B0Core, B0Local and B0TrActions. Rebuild from the independent semantics and clean producer interfaces. |
| B0Safety `faithful`, `named`, `Agrees.safe`, `SourceAgrees.safe`. B0Complete `source_agrees`, `language_guarantee` | Generalize both encoding injections, path directions and safety. Replace the recording-bearing result type. Use the original Boolean comparison downstream only. |
| B0V1Translation `Derived`, `derive`, `translate_iff`, `complete`, `excluded`, `rejected` | Prove the executable specification for both profiles and the separate construction without ordinary acceptance. Preserve the ordinary premise on success. |
| B0V1Statement `Layout`, `Verdict`, `Certifies`. B0V1Source `Matches`, `sourceOK`, `certify` | Replace disabled policy, empty generated list and equal indices. Generalize `Certifies.agrees`, `Certifies.source` and `Certifies.unique` to the reviewed scalar domain. For uniqueness recover i from the identified occurrence, j from the physical failure and length from the rows. |
| B0V1Packet `aligned`, `Attached`, `CheckedPacket`, `components`, `confirms`, `checkedPacket`, `attach`. B0V1Reading `sourceReading` | Replace the alignment test. Generalize the unconditional packet conclusion and downstream source projection with the new version and admission. Keep #608 and both row checks. |
| B0V1Plain `noCalls`, B0V1Kernel `checked`, `established`, B0V1Select `selectContract` | Replace the empty reference map argument and two-way selector. Discharge ordinary acceptance on the real call graph. Quote the actual scalar packet and prove its versioned contract. |

### Shared interfaces and the admission change

* Use ScopeFirst `Catalog`, `FirstRefusal`, `first`, `first_iff`,
  `FirstRefusal.unique` and `classify` unchanged. Use Frame `readTail`,
  ModelInputs `parseInput`, `input_exact` and `selectInput`. Use the
  existing ModelPiece `Piece`, ModelEvidence `ValueIn` and `Body` with
  their `complete`, `typed` and `preserves` proofs, including those in
  ModelLower. Their premises require actual derivations.
* Construct all ten [ModelCheck derivation fields](../../formal/experimental/f0029/ModelCheck.lean#L158-L168).
  Supply `init`, `next`, `functions` (all free definitions), `methods`,
  `predicates` and `invs` (including the generated prefix). Prove
  `helpers`, `constants`, `ranges` and `assumptions` empty. Here helpers
  are unselected actions and ranges are named aliases. Neither list
  contains the pure function or the anonymous field bounds. Apply
  `Evidence.complete`, `derive_complete` and `produce_complete` unchanged.
  Use ModelMeaning `Checked.typed`, `initial`, `successors`,
  `observations`, `safe_iff` and ModelLoad `Checked.load_eq` to reach
  the plan. The scalar-to-plan relation is still required.
* Retain SemEval `eval` and `run`, SemSystem `load`, `generated`,
  `step`, `preds`, `diagnose`, `Safe`, SemEngine `engine_none_iff`
  and `checkReported_sound`, and SemOutcome `Agrees`, `agrees_names`
  and `evidence`. These read source semantics independently of the
  classifier. Keep ScopeReceipt `Binding.ofInventory` and `Binding.reads`.
* [Scope.Bound](../../formal/experimental/scope/ScopeReceipt.lean#L94-L109)
  fixes the old admission. Parameterize the shared admission and receipt
  proof over a reviewed classifier profile with a proved catalog
  equivalence. Fix that profile in the issuing contract. Give the old
  profile an equality proof to the old decision, including every refusal.
  Re-establish `bound_inScope`, `bound_unique`, `accepts_sound`,
  `Domain.FiniteClaim`, `Outcome.FiniteViolation`, `receipt_sound` and
  `receipt_reported` for the scalar profile. Preserve ordinary acceptance,
  admission, absence of an exclusion witness and the actual safety or
  replay proof. Never infer old `InScope` from new admission.
* [RustSearchInputs.Inputs](../../formal/experimental/f0029/RustSearchInputs.lean#L16-L31)
  fixes both `Observed` and `Bound`. Generalize those fields and
  `admitEngine` and `loadInputs` together. Thread the profile through
  `RowEvidence` and `validateRows` once. Their row logic can stay shared,
  but their current types cannot admit this installation. Reuse
  RustSearchRows `sourceRows`, `coreRows`, `sameRows`, RustSearchIR
  `FirstFalse`, `Replay`, `replay_ok` and FiniteVerdict `ready`, `diagnose`,
  `accepts` and `certify` unchanged. Keep the `Run.verified` second-read
  proof body and axiom check. Its provider import and the elaborated
  theorem type change. Audit each compiled instance.

### One alignment theorem for either prefix

Let R be the written invariant list of length n, G the ordered list of
bounded field identities and δ the indicator of nonempty G. Each i below
satisfies i < n. Prove the first three rows from the reading and bounds,
the fourth from installed scope admission, and the last two at the
packet boundary. Never take a supplied slot, function number or a
successful name comparison as the offset.

| Layer | Equality to establish |
|---|---|
| Source | Each written occurrence has entry 2, list index i, its own span and a resolved declaration. Each bound has its own field, name, ordinal and span. The physical list is the optional generated head followed by requests 0 through n−1. |
| Plan and core | `stateBounds` yields no term exactly when G is empty. Otherwise the sole term is the conjunction of all G tests in field order. `Program.position` gives the ith resolved lookup. `Source.checks` prepends the optional term, `Source.index i = δ + i` and `Source.position` recovers the same ith term there. Prove the emitted predicate list has length δ + n and its evaluations agree pointwise. |
| Independent evaluation | `Frame.bounded` reports precisely δ = 1. `Frame.slots` yields the physical list. `generated` and `preds` give the same membership conjunction and ordered verdicts, including faults. Record the written policy identity separately from its effective value. |
| Scope | Check `Binding.generated` against every `CheckId` in G and `Binding.invariants` against each `OccId` in R. Use `Scope.slots` and `Slot.physical`. Prove the index search inside `Binding.reads` returns the ith occurrence because indices are distinct even if declarations repeat. Require `Outcome.Agrees` on both answers. It compares the complete slot list and effective policy, so also check generated sites and absent versus explicit policy independently. |
| Executed IR | Check all n request records before matching their ith function ID to its unique qualified name, declaration site and written reference. The IR invariant list has length n. A named replay uses `replayB` at i. The core uses `Finite.diagnose`, `Finite.accepts` and `Witness.replayNamedInvC` at j = δ + i. Check `namesSlot` and `checkReported` against j on the chronological source rows. |
| Parent | Recompute δ from the retained typed state and compare with the source inventory. Require exact checked addition j = δ + i plus matching result, occurrence, declaration, trace length and bytes. Keep all unrelated results stopped on failure. For a cover require agreement for every slot even if all values are true. |

For the inverse, j < δ can identify only the generated slot. For
δ ≤ j < δ + n the unique inverse is i = j − δ. Every other j fails.
In particular when G is empty the first request occupies slot 0. With
one or more bounds it occupies slot 1. Two true requests interchanged
must fail identity checks despite equal truth values. Check the
[wire widths](../../spock/crates/spock/src/certified_strict/search/checker.rs#L174-L185)
before conversion. Use a symbolic boundary test at maximum occurrence
with δ = 1 to exclude wraparound without allocating a huge list.

### Version and quotation boundary

The two existing meanings of `vrai.rust-search-claim/2` preclude
negotiating by the suffix. For review propose disjoint packet and reply
schema names `vrai.b1-search/1` and `vrai.b1-search-claim/1` for a new
isolated installation. Choose the transport from the sealed installation
before routing. Keep existing installations on their pinned formats.
Within the new transport choose the issuing contract once from the
source. Preserve the B0 and recording statement meanings and their own
eligibility and policy checks. Never use the installed transport as
evidence that the scalar provider was selected.

* The [wire decoder](../../formal/experimental/f0029/RustSearchPacket.lean#L9-L94)
  normalizes to a `Packet` that omits the wire schema and capture digest.
  The [quotation](../../formal/experimental/f0029/RustSearchQuotation.lean#L56-L63)
  re-reads through that decoder. Extend the checked quotation for the
  new installation to retain the schema, capture digest and selected
  contract alongside the same packet and result. Check the seal and
  expected schema independently, derive the route again for the theorem,
  and use the second-read equality on the full quoted value. A changed
  wrapper with identical normalized rows must fail.
* Keep raw byte custody in the parent. Recompute the packet digest,
  check the invocation, tools and staged bytes before and after checking,
  and compare the reply schema, process-reported issuer, proved contract,
  kind, exit and result to the same observation. No decoder probing,
  reserialization as an older packet or alternate proof after failure.
  The Lean theorem binds typed data. The parent and trusted quotation
  still connect that data to the observed bytes.
* Keep the general slot arithmetic of the deadlock-branch alignment as
  a comparison target only. `RustSearchLinks.alignOne` uses recording
  resolution and `align` consumes `Tr.TFull`. Import neither into the
  issuer. The old `claimsOf` or `noOffset` shortcut cannot prove the
  prefix case.

### Mandatory rejection in both historical directions

Treat one exchange as the sealed installation identity, run, exact
input packet, checker process evidence and exact reply. Distinguish
the packet versions from the **reply** suffix. Use these two fixtures
of the protocol on their own pins.

| Interpretation of `vrai.rust-search-claim/2` | Accepted input and matching reply | Required rejection at the other receiver |
|---|---|---|
| Provider at `cd26ecc94` with versioned issuance enabled | `vrai.rust-search/1` for closure or named invariant. Reply carries `vrai.b0-source/1` or `vrai.recording/1` matching the process issuer. | At `a8dd87b00` reject the foreign seal and exchange. In isolation the reply has a forbidden `contract` field. Even with that field stripped, a closure or invariant requires claim version 1 there. |
| Deadlock at `a8dd87b00` | `vrai.rust-search/2` for a real deadlock with enabled policy, exit 11 and a trace. The reply names deadlock and has no `contract`. | At `cd26ecc94` reject the foreign seal and exchange. In isolation reject the input schema, the absent issuing contract and the unsupported deadlock answer at their respective checks. Adding an otherwise valid provider tag cannot admit deadlock. |

Require **both diagonal acceptances and both off-diagonal rejections**
for each applicable provider and answer. Preserve the original B0 packet,
reply, receipt bytes and statement on their own installation. Check their
digests before and after the suite. Do not retroactively attach a new
envelope, reinterpret a receipt or make the old installation issue B1.
Keep a valid recording exchange and the deadlock installation's ordinary
version-1 closure or invariant reply as additional positive controls.

Run the following tests separately so a stale nonce cannot hide a decoder
that accepts the wrong meaning.

1. Exchange entire authentic, otherwise well-formed bundles in **both**
   directions at the trusted installation boundary. Resolve the receiver
   from its own fixed seal, independently of any sender-supplied version.
   Require rejection before issuance, no receipt and no fallback. A raw
   `vrai.rust-search/1` input can also be legal for the deadlock
   installation's other answers. Identical bytes alone cannot distinguish
   their senders. Reject a foreign or missing provenance binding even if
   that decoder would accept the bytes. Stop if custody cannot supply it.
2. Exercise each receiver's reply check directly with the other pin's
   well-formed claim. Hold input digest, model and run equal to the
   expected values in the test and supply a matching reply hash. Isolate
   contract presence, answer kind and result-specific schema separately.
   Require rejection on the incompatible meaning in **each** direction.
   Distinguish the authentic exchanges from these controlled variations.
3. Repeat both directions between the proposed installation and each
   historical one, including swapped input alone, reply alone and both
   together with recomputed outer hashes. Keep the trusted pin fixed.
   Test changed quotation with unchanged normalized rows. Recheck
   retained positive evidence without rerunning a sealed case.

These are acceptance requirements. The pinned decoder inspections in
section 3 do not establish that any exchange test has run.

### How to build the missing bridges

1. Prove a lexical environment relation carrying value, sort and binding
   site. Weaken it under disjoint fresh names. Strengthen by shadowing
   after proving an RHS. In [ModelResolve](../../formal/experimental/f0029/ModelResolve.lean)
   split `visit` on the actual `shared` test. Prove the raw-piece route
   for shared scalar fragments and the decomposed route for all others.
   Do not assume `hint` is total. Prove that every present operand hint
   is compatible for this grammar and handle the absent case. Relate
   `SourceSem.tyOf` to the same context, particularly for subtraction.
2. Induct on maximum dependency rank for globals. In
   [resolveInline](../../formal/experimental/f0029/ModelBlocks.lean#L189-L244)
   each pass must resolve at least the pending declarations whose
   dependencies were already resolved. Prove stability under additional
   unrelated entries, absence of recursive-stub capture, termination
   within the number of globals and restoration of written order. For
   `applyFn` prove all `#actual.` temporaries are private. Nested calls
   may reuse temporary spellings inside their own scope. Show evaluation
   of any later actual still sees the caller and the body cannot read a
   caller-only local. Reuse that proof for every call, including both
   pours.
3. Prove a field-index partition into explicit, shorthand and inherited
   cases. Translate `assignments` by declaration position. A successful
   pack corresponds to all written expressions succeeding, and one
   failed RHS prevents a returned record in either evaluation order.
   Prove range membership against the generated set and prove the
   conjunction selects exactly the bounded fields in order.
4. Induct mutually on action, statement suffix and arm list. Show
   `statements` and `walk` produce `Body` evidence. Use the identity
   (empty, false) and associativity of concatenation paired with OR
   for `pack Step.either`. For `chooseBranch` prove the two complementary
   requirements execute only the selected body. If the pure guard faults
   twice, both arms give empty results and the combined bit is true.
   Retain all candidate multiplicities. Close the frame, reachability and packet
   obligations only after these local laws hold.

## 5. Implementation sequence after authorization

### Entry and first feasibility checks

Start only after the 27-candidate analysis required by #602, B0
acceptance including Josh's signature, and an explicit implementation
decision. Agree on the profile with the scope and transport owners.
Freeze the independent judgment, source costs, verdicts and refusal
order from sections 1–2 and the protocol in section 6 before trying
to fit the producer.

1. Pin the clean library, toolchain, exporter, corpus, engine and
   installation. Reproduce each historical result on its own pin.
   Keep ordinary executions separate from strict attempts. Capture
   source, AST, IR, policy, invocation, trace and refusal stage for
   unchanged `die_hard`. The discrepancy between exits 150 and 15 is
   expected only at the two old boundaries in section 3.
2. Use independent diagnostics on the same bytes to isolate ordinary
   acceptance, both `min` resolutions, global order, `Machine.produce`,
   `Finite.ready`, scope inventory, #608 and checked lowering equality.
   A first refusal in one route does not test downstream gates. A
   diagnostic may expose a blocker, but cannot issue a receipt or
   supply a hypothesis to the structural proof.
3. Check the source-only boundary cases and all 144 public arm results.
   Before full integration obtain a generic progress proof for pending
   globals and a design review for the enabled violation transport.
   The first installed positive target is the original named violation.
   Obtain safety on a different eligible input. Investigate unchanged
   `two_phase_handshake` next under its real lowering, with the exclusions
   in section 3 intact.

### Smallest end-to-end evidence of structural reuse

Separate the source result from the installed result. The first
**structural** test spans the unresolved graph, independent
reading, actual `Machine.produce`, both loaded evaluators and the public
safety and replay consequences. Apply the same generic theorem twice,
first to unchanged `die_hard`, then to the public field permutation from
section 3. Require the exact initialization, positions, both helper
resolutions, all 144 ordered arm outcomes and fault bits, both slots,
and the six replayed edges modulo the field permutation. As a width
control, duplicating a total arm adds one occurrence **per state**
and must require no new proof. Compare compiled proof dependencies,
including calls into the unchanged B0 library. A computed table alone
or one application theorem with a fixed layout cannot establish reuse.

This is the smallest useful paired test for the first family. Run it at
J, before the scope, checker-worklist and transport proofs. It gives no
receipt. The first **installed** demonstration is the same pair through
automatic selection and `Run.verified` with separately captured bytes,
including the enabled named violation on the unchanged file. Before
closing K5 also obtain a separate safe result. Only the original file
counts towards unchanged corpus coverage. Neither public control
substitutes for the blind test.

**Earliest falsifier, at feasibility checkpoints 1–2.** On the exact
export, require the independent reading to identify the two calls,
then inspect whether the unchanged producer resolves both to the one
declaration and builds the ordered next body. If production fails,
isolate the first failed lookup or pending pass. If it succeeds,
check the raw six candidates at (0,0) before deduplication and the
one generated conjunction. Use the frozen source rules by hand as
the independent expectation until the classifier is proved. A missing
duplicate or a second generated slot already refutes the proposed
correspondence for this producer.
Stop before funding the full proof. A failed ordinary check blocks
issuance separately. An expected historical policy refusal tells us
nothing about production. Even if these probes succeed, a need for
a program-specific global schedule at G2 falsifies structural reuse.

### Proof increments

At the base, following only direct `import B0…` edges between B0 files
gives 7 files and 786 physical lines through B0Admission. B0Evidence
adds 12 files and 1,266 lines. B0V1Kernel adds 6 files and 518 lines.
The separate B0Core, B0Inspect, five B0Sem files, B0Safety and B0Complete
total 1,100 lines. Counts include definitions, comments and whitespace.

Each row budgets **additional handwritten Lean lines** for one rule or
interface including its correctness proofs. Dependencies name earlier
rows. The order is topological. The scalar rules are induction cases
abstracted over the subexpression and call hypotheses. Close them
jointly by structural size and decreasing call rank in G2. The action
rules then use the closed scalar result. Do not assume the result of
resolving a program or of running a supplied proof.

| ID | Needs | Increment | Lines | Exit condition |
|---|---|---|---:|---|
| A | none | Independent grammar, observations, costs, unique exclusions and Boolean embedding | 600–900 | All eight boundaries discriminate. Classification is independent of lowering. Dispatch keeps the B0 budget refusal. |
| B | A | Scalar scope classification and inventory compatibility | 450–900 | Lexical subtraction, pure signatures and item permutations pass. Old decisions remain equal, including refusals. |
| C1 | A | Mixed Bool and Int products, literals, lookup and injection | 170–300 | Singleton, first, interior and final projections commute with both encodings. |
| C2 | C1 | Bounded integers and generated range membership | 180–350 | Prove the literal and signed-expression endpoint paths. Preserve out-of-range values. Zero, one or many bounds yield exactly δ terms. |
| D | C1 | Checked arithmetic, comparison and fault reflection | 450–850 | Both evaluator relations handle signed extrema, negative quotients, zero divisors, the remainder exception and strict operand reversal. |
| E | D | Boolean short-circuit and pure conditionals | 300–600 | Both raw and decomposed resolver paths preserve the selected branch under compatible hints. Skipped faults stay unobserved. |
| F1 | E | Local bindings, lexical weakening and shadowing | 170–300 | Both block forms evaluate an RHS in the old context. An evaluated failing let faults even if the name is unused. |
| G1 | F1 | Positional pure calls, including `min` | 370–650 | Prove arity, typed actual staging, strict unused arguments and caller isolation with nested calls. Compare both branches and the equal-argument case of the public helper. |
| G2 | G1 | Acyclic global schedule and call-site agreement | 280–550 | Every pending pass progresses. Restore declaration order, account for unused definitions and reject either missing helper link independently. |
| F2 | C2, G2 | Partial simultaneous updates and shorthand | 180–300 | Prove the three-way field partition. Reordered RHSs read the pre-state. A failed write produces no partial candidate. |
| H1 | F2 | Guards, action blocks and action conditionals | 180–330 | Empty disabled branch, faulting guard, untaken failure and action-local lets agree under both evaluator orders. |
| H2 | H1 | Ordered nonempty choice, including six arms | 170–320 | One fold proof handles singleton, duplicates and mixed fault/success. Six arms require five joins and no extra theorem. |
| I1 | H2 | Assembly, source load, initialization and readiness | 200–400 | Derive all ten fields, the actual producer equality, exact start, empty assumptions, both loads and `Finite.ready`. |
| I2 | I1 | Request lookup, generated prefix, policy and diagnosis | 200–400 | Close the first three alignment rows and both per-state diagnoses. A prefix failure cannot be a named request. A self-loop prevents deadlock. |
| J | I2 | Fuel adequacy, path reflection, safety equivalence and executable theorem | 600–1,000 | Close the universal language claim in section 2 under the stated bounds. Separate ordinary acceptance. No scope, fixture, packet, lowering success or search premise. |
| K1 | B, I2 | Profile-indexed domain and receipt soundness | 200–400 | Close the scope row for every admitted binding. Recover independent agreement from both verdicts. Show compatibility for old callers. |
| K2 | G2 | Ordinary call edges and recursion worklist | 250–500 | Discharge the actual checker premise on the packet. Handle repeated references without assuming an empty map. |
| K3 | B, K1 | Sealed transport, selection and quotation | 150–330 | Retain the version and capture through the second read. Cross-version, issuer and fallback controls discriminate. |
| K4 | J, K1, K2, K3 | Deadlock-enabled named violation and shared validation | 220–450 | Close IR and parent alignment. Preserve mandatory policy and exact failure. Accept an enabled named replay and withhold mismatched or unsupported answers. |
| K5 | K4 | Issuance, downstream projections and dependency gates | 250–600 | Both strict polarities reach `Run.verified`, statement and proof walks discriminate, and every required control fails at its intended check. |

**Revised estimate of 5,570–10,430 lines.** CP4 allowed 5,000–9,250.
This adds 570–1,180 across K1, K3 and K4. The admission premise is
embedded in the joint claim, version identity disappears in the old
quotation, and the enabled replay spans both the observation proof and
the shared validator. Those costs were implicit in the old integration
allowance. Keep the original allowance for K2 and K5. For scale,
ScopeReceipt, SemDomain and SemOutcome contain 578 lines together,
and RustSearchInputs, RustSearchPacket, RustSearchQuotation and
RustSearchValidation contain 475. A shared parameterization that
preserves the row proof drives the low estimate. A new proof for each
affected interface drives the high estimate. Rust changes, instrumentation,
fixtures, independent reviews and host time are extra.

Charge each shared lemma once, in its first row. In particular `min`
costs G1 and G2 after comparison, conditional and local rules. A second
call costs zero additional handwritten proof lines. The six-way case
costs H2 after H1. Adding a seventh arm must also cost zero. K4 is the
increment specific to enabled replay after the reusable profile,
diagnosis and transport work. Record actual counts per row and revise
remaining estimates after the first generic proof.

### Cost attribution and the next feature

Use two ledgers. The first counts handwritten Lean, including definitions
and proofs. The second counts installation engineering, diagnostics and
validation in checkpoints. The same checkpoint can produce Lean and
Rust changes. Track actual Rust, wiring, fixture and operational costs
separately from the Lean subtotals.

| Lean cost centre | Rows charged once | Lines | Recurrence |
|---|---|---:|---|
| Language infrastructure | A, C1, I1, I2, J | 1,770–3,000 | Initial specification, typed state, assembly, indexing, reachability and theorem. New forms pay only their new cases in these interfaces. |
| Language features | C2, D, E, F1, G1, G2, F2, H1, H2 | 2,280–4,250 | One rule family per construct. The proof-increment table prices each family separately. |
| Installed infrastructure | K1, K3, K5 | 600–1,330 | Profile, transport, quotation and issuance. Reopen if the public contract or transport changes. |
| Installed feature bridges | B, K2, K4 | 920–1,850 | First scalar admission, call-map proof and enabled replay. Charge a later construct only for any new admission, checker or observation cases. |

The **language subtotal is 4,050–7,250**. The original CP4 envelope
of 5,000–9,250 already included B, K2 and K5 at 950–2,000. Adding
K1, K3 and K4 revises **installed Lean to 1,520–3,180**. The estimate
for the language is unchanged. Freeze the initial interfaces and
record any subsequent changes to shared proofs separately. A second
scalar program inside the profile must incur zero handwritten language
or issuance proof lines. Search, captures and kernel verification
still have a cost per program.

Use the following split within D, E and H1 to measure the cost of
features beyond the first witness. The right column is **already
included** in the totals. It is a planning allocation within each
rule family. Complete the full rules before claiming section 2.

| Row | Work needed by the first family | Additional in-profile cases |
|---|---|---|
| D | 270–500 for checked addition, subtraction, equality, inequality and strict less-than including fault propagation | 180–350 for the remaining comparisons, multiplication, division and remainder with exceptional operands |
| E | 170–330 for pure conditional evaluation and branch typing | 130–270 for Boolean negation, short-circuit laws and skipped faults |
| H1 | 60–110 for action blocks and let sequencing using F1 | 120–220 for requirements and action conditionals including failing guards |

This gives 3,620–6,410 lines for the common language machinery and
first family, then **430–840** for these additional cases. Keep the
choice fold, general call schedule, both prefix layouts and arbitrary
positions general from the start. A new spelling, field, helper call,
choice width or combination of proved forms costs zero new proof lines.
An extension such as a new guard form must be measured by the extra
syntax, cost, resolver, evaluation and admission cases it actually
touches. Charge no second implementation of J or K5. If either must be
rebuilt, report the failed reuse assumption and revise the estimate.

For `two_phase_handshake`, guards and remainder fall within this
allocation. Its literal-set membership and action calls are outside it.
Budget an inspection only. Quote a new estimate after the membership
semantics and #608 disposition are known. No current estimate covers
streaming bind or search-wide first failure.

### Recommended implementation checkpoints

These are proposed budgets after authorization, independent of the
eight design checkpoints. Release the next block only after its entry
conditions hold. The ranges give a maximum allocation for each block,
excluding external review queues and host waiting time.

| Checkpoints | Budget | Work and evidence required at the boundary |
|---|---:|---|
| 1–2 | 2 | Pin, inspect and run the earliest falsifier. Establish both historical positive controls and capture the exact public input. |
| 3–6 | 4 | A, C1, C2. Freeze the independent reading, both profiles, boundary tests and the mixed-state and range laws. |
| 7–10 | 4 | D, E, F1. Close scalar fault, conditional and lexical cases. Check the summary against the flat event controls without claiming first-failure agreement. |
| 11–13 | 3 | G1, G2. Require the reusable actual-staging and pending-pass proofs. Reassess here before paying for action integration. |
| 14–16 | 3 | F2, H1, H2. Prove simultaneous updates and choice with guards. Check width and a successful arm beside a fault. |
| 17–20 | 4 | I1, I2, J. Close the universal statement, the paired structural test and the source refusal for a faulting prefix. Audit dependency closure and compare costs with the two language rows. |
| 21–24 | 4 | B, K1, K2. Integrate scope and the ordinary checker on the real map. Show old profile equality. |
| 25–26 | 2 | K3. Pin the parent, packet, reply and quotation, then run both historical rejection directions and isolated new decoder checks. |
| 27–29 | 3 | K4, K5. Require installed replay on the pair, independent safety evidence, unchanged B0 receipts and all public negative controls including whole exchanges with the new installation. |
| 30–32 | 3 | Measure the frozen corpus and proof costs, inspect the next unchanged model, prepare independent statement review and seal the installation candidate. |

Allow 2 checkpoints for initial diagnostics, 18 for the language,
9 for installed integration including Rust and custody work, and 3
for measurement and freeze. Reassess at 2, 13, 20 and 29, or earlier
on any stop condition. Keep the one-shot independent run with the
custodian after freeze. A successful earlier block grants no activation.

### Two progress arguments that must remain separate

**G2** works on syntax. Give a pure definition rank zero when it calls
nothing and one plus the maximum callee rank otherwise. In a pending
pass the unresolved list shrinks because all minimum-rank entries can
resolve. Show that `scopedValue` takes the ordinary route for those
entries. Show that a missing callee stays missing even when
`resolveValue` tries a self stub, since self calls are excluded. An
earlier success must denote the same function under the extended
environment. Reorder the resolved list by the input keys at the end.
This argument needs neither the checker nor its reference map.

**K2** works on [the checker's actual worklist](../../formal/Surface/Surface/Check/Model.lean#L1302-L1321).
For each action a, no enqueued key may equal a. Count the initial
reference list length, plus the lengths of the outgoing lists of
each distinct reachable function, plus **one** final empty-list
iteration. Duplicate edges consume pops even though an already seen
callee does not expand again. For two edges to one leaf this gives
three iterations. Verify the real lists including both `min` calls,
and compare the sum with [`Surface.checkDepth`](../../formal/Surface/Surface/Syntax.lean#L367-L370).
Either prove that bound for the actual map or reduce the pass on the
particular packet through a uniform tactic. Do not infer reference
counts from the number of declarations or assume that checker
completeness follows from G2.

### Stop conditions

On any stop, preserve the smallest public reproducer, exact failed
judgment, required extra hypothesis, last successful gate and measured
cost. Keep sealed failures under the custodian until adjudication.

* **Before construction**, stop on an unaccounted discrepancy in the
  unchanged input, exporter, arm observations, scope policy or actual
  lowering. Isolate a single failed equality before proposing a repair.
  Expected old refusals are regression targets. Neither a source edit nor
  a model-specific route may make the witness pass.
* **Language proofs**, stop on a permitted form needing a handwritten
  schedule, helper resolution, translation or invariant proof, loses a
  fault or duplicate, or violates an evaluator fuel inequality. Never
  shrink the language or budgets to make a proof close. If `O` fails
  on an otherwise eligible input, record an ordinary-checker limitation.
  Continue the independent construction. If that input is the unchanged
  integration target, stop its issuance work and report the blocker.
* **B and K1 through K5**, stop if old results change, #608 weakens, a third
  answer shape is needed, policy or physical identity becomes ambiguous,
  an approved claim changes meaning, or verification requires a second
  validator or a recording dependency. Any accepted substitution or
  retry after selection blocks freezing.
* **At every gate**, stop if its line or checkpoint budget is spent
  without its generic result or a frozen host limit is exceeded.
  Report the open obligation or resource separately from a semantic
  violation. Hold activation for independent review, clean installed
  acceptance, the sealed challenge and Josh's approval of the new
  statement.

### Verification and measurement plan

1. Prove the public source statement independently of the packet proof.
   Audit the compiled issuer, the actual packet proof and selection
   imports. Ban `Pipeline.Surface.Tr` and `Pipeline.Surface.Verify`
   transitively in imports and in constant types, definitions, proof
   bodies, constructors and recursor rules. Require exact-copy,
   alias-hidden-copy and import-only controls plus a clean control.
   Compare the independent dependency inventory and review every new
   match. Separately audit axiom use and the statement-only closures
   under #577. Include both
   public projections, the gate, completeness, exclusion, agreement
   and uniqueness. Reject proof-side premises, empty inventories and
   premature activation. New approvals and Josh's signature are required.
2. Route once by syntax and budget, with #608 in force for every route.
   Keep the installed B0 and recording baselines on identical inputs.
   Try cross-contract substitutions, altered source/IR, crossed nonces,
   a missing row with adjusted count, empty evidence, an invented edge,
   a dropped duplicate request, shifted slot, wrong range grouping,
   absent versus explicit policy and a missing mandatory check. Force
   proof failure with an otherwise accepting fallback available. Require
   no retry and no claim. Test nested binds under both answer shapes
   after packet substitution, and run the independent refusal controls
   against each retained installation. Include all seven negative
   control groups from integration CP3, especially swapping exit 12
   for 11 and substituting a different legal trace with a fresh digest.
   Require the latter to fail against the retained engine rows even
   when it passes semantic replay. Test replay separately on controlled
   inputs so an earlier custody failure cannot mask a missing check.
3. Measure the exact source and corpus revision, exporter, proof library,
   binaries, flags and host. Compare on identical packet bytes wherever
   both providers accept that transport. Otherwise report separate
   runs on the same source and explain the incompatibility. Retain
   first failures and refusals in the denominator. Record changed
   handwritten declarations and lines, unchanged declarations actually
   reached by proofs, new obligations per construct, kernel heartbeats,
   wall time, peak resident memory and receipt bytes. Separate clean
   build, ordinary engine search, capture, verification and replay.
   For public benchmarks use one cold and three warm runs and report
   each sample and the warm median. No retries of sealed inputs.
4. Publish exact counts on the frozen #606 census by identity and
   selection reason. Separate eligible, admitted, verified safe, verified
   named violation, other failure, unsupported, exhausted and evidence
   error.
   Record agreement with independent expectations and any available
   legacy differential on the same inputs. Require at least one newly
   certified unchanged corpus identity and both polarities across the
   suite. Report zero as zero. Do not substitute edited examples for
   coverage. The trusted boundary still includes the Lean kernel,
   input decoding and source/exporter provenance, observed execution
   and parent custody, tool pins and installation. Distinguish proved
   model semantics from observed binary behavior.

## 6. Independent challenge requirements

### Authority and freeze

Apply #556 custody to the scalar subset in #602. Passing this subset
leaves the broader #556 language and driver criteria open. The following
case counts and distribution are proposed for agreement **before**
implementation. The public witnesses and controls in sections 3–5 are
development evidence. Exclude them and their renamings from the holdout.

1. Commit the agreed protocol, outcome taxonomy, observation format and
   resource envelope. Freeze the supported CLI, automatic selection,
   grammar, both cost profiles, statement, proofs, checker, exporter,
   engine, toolchain, installation and budgets by digest after review.
   Pin the old installations separately for compatibility checks.
2. Only then have the coordinator commission an independent author from
   a different model family. Implementers supply no programs, seeds,
   expected answers or oracle. The coordinator retains custody of the
   private inputs and answer key. The oracle derives expectations from
   the source rules and frozen policy, independently of both evaluators,
   the checker, captured rows and the producer.
3. Before execution seal the exact source bytes, selected names, options,
   independent observations, expected results, control transformations,
   designated rejection stages and run manifest. Include resource caps,
   acceptable exit codes **per case**, allowed diagnostic stage and the
   required receipts or their absence. Seal any rule for resolving a
   trace tie in advance. Retain the digest of each artifact.
4. Run the installed CLI with automatic selection once per sealed case.
   Record every attempt. Keep originals immutable. Derive packet
   mutations from retained bytes under the sealed plan and check each
   once. Independent kernel checking and replay consume those artifacts.
   No retries, case replacement, manual proof selection or tuning.

### Required positives

Propose ten unseen finite scalar programs within both profiles and the
host envelope, five safe and five with a named violation. For **each**
verdict require the four combinations of δ in {0,1} and deadlock enabled
or disabled, plus one independent case. Include both absent and written
true policy, multiple bounds sharing slot zero, later offending requests,
duplicate names, and at least one enabled named violation with a generated
prefix. All ten must exercise `vrai.b1-source/1` through `Run.verified`.
A legacy receipt or an early refusal on a positive fails the run.

Require a coverage ledger across the ten for declaration and field
permutations, mixed state, signed arithmetic, nested positional calls,
unused parameters, local shadowing, short-circuiting, partial simultaneous
writes, shorthand, disabled alternatives, duplicated successors, self-loops
and varying choice widths. Include masked faults on reachable states.
Require every listed behavior to be exercised, with an observation that
would distinguish its omission. Unreachable syntax alone is insufficient.

For each case retain the typed source identity, all sites, request indices,
physical slots, generated members, written and effective policy, costs,
starts and the independently computed finite reachable set. For each
reachable state retain the **ordered** candidates before deduplication,
step fault, slot verdicts and both local diagnoses. Compare source and core
observations on the same states separately from checking the receipt.
A set comparison alone cannot expose lost duplicates or masked faults.
Bind every result to the original invocation, executed IR and packet.

| Required CLI result | Independent acceptance check |
|---|---|
| `certified`, strict exit 0 | Recheck the nonempty cover, count, unique typed rows, starts, every outgoing edge and every mandatory and requested check, including policy and full slot agreement. All independently reachable states must be covered. Check any extra rows too. |
| `certified_violation`, strict exit 1 | Recheck the exact retained chronological trace, initial state, length, clean prefixes, real edges, defined final observations, matching first false slot on the last row under both local checks, occurrence i, slot δ + i, spans and stopped results. Reverse only for the core witness. An alternative valid path cannot replace the captured one. |

### Controls and decision rule

Keep controls outside the ten. Before mutating artifacts, demonstrate
acceptance of each original on its own pin. Use eligible historical
answers for this step. The enabled named violation is a refusal on the
old installations. Enforce the pin comparison in the new installation
boundary, including when replaying compatibility cases. Record old
decoder behavior separately. Exercise internal checks directly when
an outer refusal would hide them. Never count diagnostic success as a
receipt.

| Family | What must discriminate |
|---|---|
| Exclusions and limits | Exact first reason, site and structural path on overlapping defects. Check both sides of all eight limits at the appropriate layer, including isolated arithmetic at the wire maximum. A grammar exclusion may select recording. Use cases unsupported by both for terminal unsupported tests. Budget exhaustion must identify the resource and never retry. |
| Semantic refusals | Unmasked arithmetic faults, simultaneous success and fault, generated failure, enabled deadlock and differing first failures under the two orders. Check the full independent summary and the actually observed execution prefix separately. Include a failing child beside a later parent fault. Reject the faulting prefix even if the engine reports the child. No named or safe receipt on those failures. Pair disabled actions with a self-loop control. |
| Executed eligibility and custody | #608 under both answers, before and after executed-program or packet substitution. Include all seven integration CP3 groups at `a887ec7da`, corrupted covers and traces, altered origins, shifted slots, reordered true predicates, missing mandatory checks and policy substitutions. Reject at the designated check. |
| Selection and proof | Retain positive B0 and recording controls on eligible inputs. Force an eligible B1 verification failure where recording could otherwise succeed. Require one selection, no alternate proof, no retry and no receipt. Distinguish exhausted search, unsupported input and invalid evidence. |
| Cross-version substitution | Run the complete section 4 matrix, including the two historical receivers against **each other**. Seal separate expected stages for whole exchanges and isolated reply checks. Include changed issuer with the same answer and changed capture with identical normalized rows. Retain both directions and unchanged B0 receipts. |

A positive needs the exact result and independently checked receipt.
A negative needs its exact sealed outcome, including the refusal stage
and receipt status. A crash, timeout on a positive, missing inventory,
unplanned fallback, wrong-stage rejection or accepted substitution fails
the run. Require zero mismatches and zero per-program frontend changes
or proofs. Preserve all attempts, wall time, peak memory, artifact sizes,
diagnostics and trust assumptions. After adjudication minimize failures,
repair the general rule under review, refreeze and use a fresh holdout.
Keep challenge results, corpus comparison, statement review, installed
acceptance and Josh's authorization as separate decisions.
