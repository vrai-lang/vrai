# F0030. What a Spock proof covers

Status: Draft

The order of work on language coverage and proofs across sizes was
accepted on 25 December 2026. The proof scope was revised on 26 December.
Only the [hosted replay budgets](#proposed-hosted-replay-budgets) remain proposed.

Give Vrai a model, a claim and, when needed, an invariant. Get a checked
proof, a checked counterexample or a reason the check stopped. A proof
for three managers can avoid listing states and still tell us nothing about four.

**What varies | What is proved | Who supplies the invariant**

Every positive manager count | consistency and fault freedom | the author supplies [`State::consistent`](../spock/specs/tcommit.spock).

For that first target, vary only `RM` and the maps that grow with it. Numeric
constants, other collection bounds, topology
(rings, graphs, quorums), data domains and record and message shapes stay fixed.
The [parked theorem](https://github.com/vrai-lang/vrai/blob/7f27bcb347fde5f4e6840429b416e82eab80bf77/formal/experimental/f0029/FamilyCommitSafe.lean#L27-L39)
already proves safety for every positive count on Pipeline.

## Approved on 25 December 2026

* Only **f0** counts for [language support](F0019-surface-semantics.md).
  Require semantics and a checked route for the combination requested.
  The [provisional language matrix](research/language-coverage.md) pairs
  fixed examples with counterexamples and lists untested contexts.
  An unread test-only setting may be omitted by name and occurrence for
  a partial result only. Never use `expect` as evidence.
* In the temporal lane, land branching properties first. Probability stays
  in scope and follows immediately after branching.
* Match Rust. [Safety](../spock/crates/spock_engine/src/properties.rs) checks
  excluded starts, boundary successors and changing steps as applicable.
  [Liveness](research/temporal-obligations.md) uses admitted paths plus stuttering,
  raw enabledness and actual admitted pairs. Require an admitted start and
  fair extensions from every reachable state for a positive. Retain constrained scope.
* Enable `experimental-ghost-carriers` only in the experimental build.
* **Finite source replay** defaults to 10,000 distinct states. Josh removed
  the 100,000-state ceiling on 25 December 2026. Accept any positive
  `--experimental-source-limit` that fits the platform. A closure exactly
  that large is eligible. Only a complete closure can prove safety by replay.
  A checked counterexample needs one reachable path to a failure, even if
  the closure is larger. The experimental trace reader preserves the type
  and exact value of fixed-width state fields from Spock's report.
  The [trials](research/2026-12-25-finite-cap.md) show how costs vary.
  Time, memory and separate temporal limits still apply.
  The experimental [temporal quotient](https://github.com/vrai-lang/vrai/pull/878)
  reduces only the search. A result still requires finite replay on the source
  graph. An abstract cycle supplies no counterexample. A property without
  a proof stays open along with its fairness.
* The experimental [fair progress selector](https://github.com/vrai-lang/vrai/pull/935)
  can discharge all properties and fairness by induction from the requested source
  and imports. Require a full proof including any step properties. A state or step
  constraint rules out this route. Preserve the earlier result and its omissions.
* The [26 December decision](#proof-scope-approved-26-december-2026)
  revises how the command identifies what varies. The model file stays unchanged.
* **What counts as an every-size proof.** The theorem quantifies over the whole
  requested domain, with no upper bound. It may go through finitely many cases
  if Lean proves that they suffice for every size and a generic rule derives
  the bound from the source. A supplied cutoff or model-specific Lean does not
  count. Label such a proof **cutoff-enumeration (bound=k)** and report its bound
  and cost. Keep it apart from **symbolic-preservation**, which lists no cases by
  size. Both count in the family report and never in the 294.
* Prove safety on two or three families before widening the rules.
  [#517](https://github.com/vrai-lang/vrai/issues/517) still requires safety
  and fair liveness on the same family.
* On a user's machine, stop by default at **10 minutes of elapsed time or
  8 GB of memory**, whichever comes first. Let users raise either limit.
  Report **not proven** when a limit is reached. These defaults are a
  starting point and can be revised. Larger CPU budgets are for hosted runs only.
* **Current capacity** is two language lanes, one large-model lane and
  one lane for `tcommit` across manager counts, running in parallel.

### Probability on finite reachable state spaces

Each requested [reachability property](../spock/docs/rfds/RFD0012-branching-and-bounded-properties.md#when-retries-are-random)
must hold at every initial state for **all fixed positive weights**. The
scheduler picks an enabled arm using the history so far. Its outcome
probabilities are positive, sum to one and stay fixed for that state and arm.
At a dead end the state repeats.

For `almost_surely(eventually(P))`, every such distribution and every scheduler
must satisfy this test. For each integer `m ≥ 1`, some finite `n` makes the
chance of missing `P` from step 0 through step `n` less than `1/m`.
The time needed can depend on the weights, scheduler and target precision.

Keep f0 Mathlib-free. In a separate package, prove once for all models in
scope that this test is equivalent to eventually reaching `P` with probability
one in Mathlib. Use [`ProbabilityTheory.Kernel.traj`](https://github.com/leanprover-community/mathlib4/blob/v4.37.0/Mathlib/Probability/Kernel/IonescuTulcea/Traj.lean#L512-L539)
(Ionescu–Tulcea) for history-dependent schedulers. Match finite prefixes,
then apply [continuity from above](https://github.com/leanprover-community/mathlib4/blob/v4.37.0/Mathlib/MeasureTheory/Measure/Continuity.lean#L220-L228)
to the shrinking events of missing `P`. Verdicts do not wait for this theorem.

[Mathlib v4.37.0](https://github.com/leanprover-community/mathlib4/blob/v4.37.0/lean-toolchain)
matches [f0’s Lean pin](../formal/experimental/f0/frontend/v11_temporal/lean-toolchain).
The trajectory import pulls in about 2,850 Mathlib modules. Use the
[selective cache](https://github.com/leanprover-community/mathlib4/blob/v4.37.0/Cache/README.md#L11-L19).
The [full release CI job](https://github.com/leanprover-community/mathlib4/actions/runs/49629609824/job/152846781376)
spent 80 seconds retrieving the cache and 4 seconds building from it.
The compiled Mathlib library used about 6.4 GiB on disk.
Cold build time and the bridge’s own cost remain unmeasured.

## Standalone fairness (approved 26 December 2026)

For a fixed model that declares fairness without a temporal property or a
fair refinement request, safety alone leaves `fairness` open. The experimental
[continuation claim](../formal/experimental/f0/frontend/statement_v11/ContinuationStatementV11.lean)
requires Lean to check every expanded action at every reachable state. From
each such state, one legal infinite continuation must satisfy **all** weak
and strong fairness clauses together. A fair path from the initial state
can miss a reachable branch with no fair future.

Only this evidence removes the fairness occurrence. Every other omission
remains, and only an empty omission list permits a full result. The finite
checker reuses the safety closure. A missing witness, a faulty action, an
empty clause expansion or safety induction alone leaves fairness open.
The safety verdict stands in each case. The claim establishes consistency
of the declarations and makes no termination guarantee. The CLI
`exercise-some` group `continuation` checks the distinction.

The experimental CLI binds the ordered clause instances to the request,
statement, model and contents of the entry and each import in the checked
graph. The corpus check recomputes that digest before removing the exact
fairness occurrence. This catches stale or swapped evidence in saved
results. Receipts remain unsigned and rely on the audited checker run.

## Proof scope (approved 26 December 2026)

On both backends, inputs the selected model leaves unset vary together under
their types and assumptions. Assignments, including inherited ones, stay fixed.
The experimental `--vary NAME[=DOMAIN]` opens a named input without editing
the model. A bare name asks for all admitted values. A bounded request
includes both endpoints. Never infer a parameter’s role from its name or use.

A plain proof of `tcommit::three_rms` reports the three-manager instance
and points to `--vary RM`. Plain SMT keeps its grading and exits. Experimental
`--backend kernel` requires audited Lean evidence for the decoded graph.
SMT evidence never earns kernel credit.

The checkout build with `experimental-source-certificate` accepts one local
source and model for an experimental request. Selecting either backend
explicitly requires a proof even without `--vary`. For example, an expected
invariant failure can pass a plain suite run but cannot pass `--backend smt`.
A `--vary` request selects the kernel unless the user explicitly selects
`--backend smt`. SMT can open bare names together.
The kernel can open one atom type for every positive size or
one integer for an inclusive nonnegative interval. For example, `--vary RM`
on `tcommit` asks for every positive count. On `barrier`, `--vary N=1..16777216`
asks for a range. The reader’s upper limit cannot supply a missing bound.
Unsupported domains and joint kernel requests remain incomplete.

Fixed kernel proofs reuse the source certificate checker. The first open
kernel request builds the family and number modules separately. For an unset
input, Lean checks that the temporary binding used by the replacement
theorem is the only change to the decoded graph. The CLI exercise
`prove-scopes` checks the resulting receipts and refusals.

For a
[conditional recurrence](../formal/experimental/f0/frontend/v11_recurrence),
the experimental `prove --backend kernel` headline identifies the constrained
implication on admitted fair runs. For each binding, all steps after its own
cutoff must take that action or stutter. Under that premise the goal recurs.
In JSON, `conditional_recurrence` carries the same occurrence, condition
and premise as `result.receipt.conditional_recurrence`.
A proved implication with an impossible premise is vacuous. An open sibling
keeps the overall request incomplete even when the implication is proved.
The CLI recipe `prove-recurrence` exercises these cases.

The experimental cutoff checker can follow a [match on a local enum](../formal/experimental/f0/frontend/v11_family/README.md#matching-a-local-enum).
For `voucher_life_cycle::three_vouchers`, [updates by one worker](../formal/experimental/f0/frontend/v11_family/README.md#when-a-worker-updates-only-its-own-entries)
leave every other voucher’s view unchanged. One voucher suffices to
witness a failed invariant. Lean checks fault freedom and the published
`consistent` invariant for all positive counts, with deadlock checking off.
The `prove-cutoff` recipe also checks a shared write that breaks this
argument and exposes an invariant violation at two workers.

When checking combinations of worker views from a finite replay, Lean
can recover the initial shared fields from any retained worker's view.
It checks all starts, the authored invariants and closure under steps
even when the replay is incomplete. The `prove-cutoff` recipe tests
this on a registry that publishes after all workers have checked in.
The command also estimates how much the product grows with the first
two workers. On the station control this puts replay first even though
the state has no shared fields. The direct check remains a fallback.
The checker can also project individual views from the three-worker
replay. It uses the smaller cutoff only if Lean proves that every
combination it admits satisfies the same checks. Lean also checks that
a tree lookup can accept a worker's view only if that view occurs in
the tree. This holds regardless of how the proposer ordered the tree.

The [cutoff](../formal/experimental/f0/frontend/v11_family/README.md#the-proof-by-cutoff)
is the maximum of the invariant limit and the limit for starts,
transitions and deadlock. Lean only needs to run the transition
through the latter. The `prove-cutoff` recipe includes a capacity
violation that needs three workers to refute the invariant, beyond
the limit for checking a step against individual worker views.

Lean checks the effect of each alternative separately. When a worker
[updates only its own entries](../formal/experimental/f0/frontend/v11_family/README.md#when-a-worker-updates-only-its-own-entries),
a branch that returns the input state cannot break successor closure.
The election control in `prove-cutoff` checks both the saving and a
broken return that changes the winner. The nomination variant checks
the board before choosing a worker. Lean keeps the witnesses for all
successful guards before applying the same rule to the choice.

A worker can also add or remove itself from an input set. When a
view omits that worker, union and difference with its singleton
preserve membership for every retained worker. Intersection can
remove other workers. The `prove-cutoff` recipe checks all three
operations on [access grants](../formal/experimental/f0/frontend/v11_family/controls/access.spock).

The same rule applies to messages that store the acting worker in an
atom field. A view that omits the worker cannot contain the message.
Lean checks the selected constructor and field, and checks the whole
successor’s shape before using that fact. In [delivery](../formal/experimental/f0/frontend/v11_family/controls/delivery.spock),
one recipient suffices. Changing the destination independently
allows a misdirected delivery with two recipients.

For published
[`two_phase_btm::three_rms`](../spock/specs/two_phase_btm.spock), resource
managers update their own entries, while a transaction manager can
write shared fields. The checker keeps all fields in individual views
and pairs just the resource managers' map entries. Lean verifies that
each transaction manager copies both maps unchanged. The `floor` and
`discussion` controls check when these pairs suffice and when the
session field must stay in the pair. With `--vary RM` the cutoff of
two for `two_phase_btm` covers fault
freedom, deadlock freedom and the declared `State::consistency` for
every positive size. The [deadlock check](../formal/experimental/f0/frontend/v11_family/README.md#repeated-guards)
needs only two managers because the decision guards test for a
committed manager with opposite signs. The command remains incomplete
for `fairness@6`.
The `prove-cutoff` recipe checks this and a copy that permits conflicting
decisions.

An action can also [choose a worker from a set](../formal/experimental/f0/frontend/v11_family/README.md#choosing-a-worker-from-a-set).
Each retained worker must have the same membership on both sides.
Keeping a chosen worker preserves a branch. In the other direction,
a deadlock must leave every choice on the smaller view disabled.

For [equality of fixed sets](../formal/experimental/f0/frontend/v11_family/README.md#equality-of-fixed-sets),
Lean checks that the sets are in the evaluator's order and that the
view preserves all members. This works also for entries of a worker map.

For [equality of worker sets](../formal/experimental/f0/frontend/v11_family/README.md#equality-of-worker-sets),
a difference needs only one worker, including when one set is
the entire population. The proof uses the checked order of both
sets to turn agreement on membership into equality of lists.

For [quantifiers over sets of workers](../formal/experimental/f0/frontend/v11_family/README.md#quantifying-over-a-set-of-workers),
the cutoff proof preserves the first member that stops evaluation.
The kernel checks order as well as membership so a later answer cannot
hide an earlier failure.

For a [map indexed by a fixed enumeration](../formal/experimental/f0/frontend/v11_family/README.md#maps-indexed-by-a-fixed-enumeration),
a cutoff view retains all keys and restricts their values. Lean checks
that the map is total and that each lookup or update uses the same
constructor in both views. The worker and shared projections traverse
the entries once. Lean checks that projecting each value preserves
the key order, including on the seven desks in [office](../formal/experimental/f0/frontend/v11_family/controls/clerks.spock).
It also preserves [whole-map comparisons](../formal/experimental/f0/frontend/v11_family/README.md#comparing-entire-maps)
when each fixed key leads to a value whose equality survives restriction
in both directions. A [map comprehension](../formal/experimental/f0/frontend/v11_family/README.md#rebuilding-a-map-over-fixed-keys)
can compute a new value for every fixed key. Lean checks the resulting
table or the first failure in constructor order.
For a [returned map over workers](../formal/experimental/f0/frontend/v11_family/README.md#rebuilding-the-worker-map),
Lean checks each retained row and allows one extra worker to preserve
the first fault or gap in the original order.

For [function calls inside values](../formal/experimental/f0/frontend/v11_family/README.md#function-calls-inside-values),
the cutoff checker verifies the arguments in the caller and the body
in a fresh frame. Lean checks that both views use the same function
text and the evaluator's remaining fuel.

For a literal map, the cutoff proof can instead check that the lookup
key and every possible result survive restriction unchanged. A missing
key still faults. This rule does not assume that the map is total.

For [quantifiers over a fixed list](../formal/experimental/f0/frontend/v11_family/README.md#quantifying-over-a-fixed-list),
the cutoff can include witnesses from every visited element. Lean checks
the short-circuit order and that the same literals occur in every view.
Choices can include [fixed sets](../formal/experimental/f0/frontend/v11_family/README.md#choosing-a-fixed-set)
of local element types even when the state stores no such set.

For [arguments passed to actions](../formal/experimental/f0/frontend/v11_family/README.md#passing-values-to-actions),
the cutoff checker can try a local shape when a constructor alone leaves
it ambiguous. Lean checks both the argument and the called action at
that shape.
For maps indexed by the varying workers, Lean can
prove equality on every view and preserve inequality by keeping one
differing key, with the same requirement on the values.

For [groups of finite views](../formal/experimental/f0/frontend/v11_family/README.md#grouping-finite-views),
the kernel can check many assignments to record fields and map entries
together. For a set of flat values, a Boolean cell per possible element
preserves membership and order in each view. Membership and linear
comparisons can trigger a split over a finite input. Lean checks coverage of
all child cases when the proof spans several parts. The step obligations
at each size through the cutoff stay the same. A successor that
establishes the invariant independently can leave the input fields
symbolic. For a guard known to return a Boolean, a smaller finite split requested
by its body can go first. Every case still checks the entire action.
A choice over two or more literals can share one proof
for all choices when a fresh cell holding any member suffices to
check the body. Lean verifies freshness, coverage and the guarantee
of a successor, if used. This also applies inside a called action when
Lean can evaluate the arguments and check the body with those bindings
at the remaining depth. Each alternative can split several inputs independently,
dividing a fixed allowance among the children at each split. If a
local case still needs a split, the outer proof can first split on
the input requested by the action in the original group. Lean
checks all cases for safety. For these independent alternatives the
kernel checks each split on a shared input in a separate proof part.
When deadlock freedom is requested, at least one
alternative must guarantee a successor in all its cases. When that choice
depends on a common input, Lean can check a different guarantee for
each value of that input. A universal test on an output element can
also follow from the same test on an input element when Lean checks
equality of all its operands. Positive membership in a union also
survives when the key stays the same and Lean verifies that every
input member remains in at least one output set. This implication
does not transfer absence. For a conditional, Lean can check the
guard and chosen result on each possible input path separately. A
failed alternative may only be dismissed on inputs that Lean shows
violate the declared invariant. If both branches of a conditional
give the same Boolean, a proof that the guard itself returns a Boolean
can suffice without choosing its value. This also works for negation
when the operand provably returns a Boolean. If a `require` returns a
Boolean and the body is safe on all admitted states, Lean can discharge
safety for the guarded action without deciding the guard. No successor
is guaranteed by this rule. For membership or emptiness of a union,
intersection or difference, Lean can prove the guard returns a Boolean
by checking that both operands return lists and any membership key
evaluates successfully. For a union, a positive membership test on
either side then settles the result even when other membership bits
are unknown. The method remains `cutoff-enumeration`.

In the [kernel family survey](research/2026-12-26-kernel-families.md),
declared state ranges blocked 12 unbounded requests at the proof stage.
Symbolic preservation follows the range values and container shapes returned
by initialization and each branch. It handles records, tuples, options,
results, sets, sequences and maps, including their keys. The cases must
close under all steps within the proof budget. A container whose length
depends on the open domain can still block this method.
Range checking can erase fields that guards and pattern matches still read.
Each case retains concrete Booleans and constructor tags in those positions,
including inside map entries. For example, a match can distinguish `None`
from `Some(item)` while the item itself stays symbolic.
It copies the remaining fields independently from an arbitrary state,
leaving the domain size symbolic. A start or successor must equal the case
reconstructed from its own fields, so a write outside the range cannot
match. The kernel checks range membership, invariants and any requested
deadlock check on each case. The `prove-scopes` controls compare rejected writes
with Spock’s concrete range violations.

An every-size claim requires the reader to load every positive size. When
symbolic initialization stalls on a bounded state and the program uses
`maps`, the prover checks the source with fresh names at the first key
count for which two values per key exceed the map limit (55). It reports
a set budget gap only if the kernel confirms the reader’s refusal there.
The request stays incomplete. This size supplies neither a proof cutoff
nor a claim about the first failing size of the source.

Text and JSON distinguish the requested and proved domains. Report `scope`
(`instance`, inclusive `range`, or `every` with no upper bound on the count),
`backend`, `method`, `varying` with anchors and domains, checked duties,
constraints and `omissions` by occurrence. Bind the exact request, source,
imports and claim. Count a family, domain and claim once across methods,
apart from the 294. Keep ranges separate from unbounded claims. Authored
variants such as the strengthened two-phase examples are benchmarks only.

For a type that varies, the experimental [cutoff checker](../formal/experimental/f0/frontend/v11_family/README.md#the-proof-by-cutoff)
can use the execution graph of one worker to restrict the small states it checks.
Lean verifies that the views cover all starts, stay closed under every step,
and satisfy the original duties in combination. For the published `two_phase`,
the bound is two and the original three-manager claim follows by specialization.
The invariant check needs only enough workers to witness a failed clause.
The kernel still checks transitions through the full bound, including any
additional workers needed to witness a violation of successor closure.
A choice from a fixed literal domain can use the same value in every view
when Lean checks that each value is preserved by restriction. For values
that fit several shapes, Lean checks the choice and the action body at
the same candidate shape. A deadlock needs evidence for every alternative,
including every fixed subset when the choice ranges over a fixed powerset.
Set intersection and difference preserve membership at each retained
element, so both can occur in guards and updates on this route.
For a local operation with an unknown result shape, the checker can use
an operand to propose one. It checks the full operation at that shape
before extending the environment for steps and deadlock checks.
For `all` and `exists` over fixed lists, overlapping constructor tags
can give several candidate shapes. The checker accepts a candidate only
when it fits every literal and supports the quantified body.
An action that chooses from a set of fixed values can keep the same choice
on every view. Lean checks membership in both directions, including when
the set is empty, before using that fact to transfer steps and deadlocks.
For [quantifiers over those sets](../formal/experimental/f0/frontend/v11_family/README.md#quantifying-over-sets-of-fixed-values),
Lean also checks the order of the members. It preserves the first
decisive result, including an earlier fault or evaluation gap.
A state can also store a worker directly in a record or enum field.
Grouped checks reserve room for each stored reference in addition to
the witnesses required for a bad step. A map with fixed keys needs space
for all its entries at once. A one-worker replay is available
only when every state can be projected onto any one worker.
The CLI recipe `prove-cutoff` checks this route and its negative controls.
It also checks an [identity comprehension](../formal/experimental/f0/frontend/v11_family/README.md#collecting-a-set-unchanged)
over a fixed tool type as the number of workshops varies.

The experimental cutoff checker can keep [fixed integer ranges](../formal/experimental/f0/frontend/v11_family/README.md#fixed-integer-ranges)
in each worker's state. Lean checks that the integer cases cover all
writes and that each case passes the declared bounds at every worker
count. The `prove-cutoff` recipe rejects writes past either endpoint,
even when the authored invariant would allow them. For [sets of tuples](../formal/experimental/f0/frontend/v11_family/README.md#sets-of-tuples-with-bounds)
it checks every member, including those that disappear in a smaller view.
A value from a narrower integer interval also fits a wider one if both
endpoint checks pass. The choice of values stays unchanged. Order
comparisons also work across different intervals because views
preserve both integers.

The cutoff proof can [quantify up to a stored integer](../formal/experimental/f0/frontend/v11_family/README.md#quantifying-up-to-a-stored-integer).
It charges for the longest possible interval but checks the actual
ordered list of values, including the empty list. A bounded endpoint
can include addition and subtraction. The source evaluator still
reports overflow at each operation. A local integer's interval can
also shrink in a branch whose guard excludes one endpoint.

A [group selected from a fixed list](../formal/experimental/f0/frontend/v11_family/README.md#iterating-over-a-group-from-a-fixed-choice)
can pass through a call and supply the domain of another quantifier.
The proof keeps its exact order so early failures remain visible.
For [stored sets of tuples](../formal/experimental/f0/frontend/v11_family/README.md#testing-members-of-a-stored-set),
Lean instead checks that each test returns a Boolean before it uses
one deciding member as a witness.
For a [fixed list](../formal/experimental/f0/frontend/v11_family/README.md#stopping-early-on-a-fixed-list),
a deciding test suffices even when earlier answers can change,
provided Lean checks that every test in the view returns a Boolean.
The same argument covers [a computed range or ordered group](../formal/experimental/f0/frontend/v11_family/README.md#stopping-early-on-a-computed-list)
when both views see the same list. A [range inside a test](../formal/experimental/f0/frontend/v11_family/README.md#a-range-inside-an-earlier-test)
requires both endpoints to succeed, including the overflow check
at each intermediate addition or subtraction. For a [fault inside the loop](../formal/experimental/f0/frontend/v11_family/README.md#the-witness-for-a-fault-inside-a-loop),
keeping the witnesses for that test would require the fault to
agree with a Boolean in the view, a contradiction. Evaluating the
domain can still fail.

For [short-circuit tests](../formal/experimental/f0/frontend/v11_family/README.md#short-circuit-tests),
one true operand witnesses a true disjunction. One false operand
witnesses a false conjunction. Both rules require a Boolean result
for the left operand in every related view. A fault there still
takes precedence over the right operand.

The experimental [atom set check](../formal/experimental/f0/frontend/v11_family/README.md#counting-the-members-of-an-atom-set)
keeps `k + 1` members to witness a failed limit of `k`. For a computed
set such as a union, Lean first checks that evaluating the expression
on a view preserves exactly the retained members. In `consensus::three_values`,
`--vary Value` covers fault freedom and the declared `inv` at all positive
sizes. Two values suffice. A successful guard certifies that the
input field is empty. Writing just the chosen value there leaves
every view omitting that value unchanged. The checker must verify
the field index and the identity of the worker in the singleton.
The `live` model still has temporal and fairness settings outside
this safety proof. The CLI recipe `prove-sets` exercises both requests.

For [sets of fixed values](../formal/experimental/f0/frontend/v11_family/README.md#testing-sets-of-fixed-values),
the experimental checker can prove that restricting the workers preserves
emptiness and subset tests. The `prove-cutoff` recipe checks that one
terminal cannot use a badge issued only at another.

When each worker contributes a local set of fixed values, the experimental
[union check](../formal/experimental/f0/frontend/v11_family/README.md#collecting-a-set-from-every-worker)
keeps one owner to witness nonemptiness or the first failing worker to
witness a fault or gap. The `prove-cutoff` recipe tests a lock that waits
for every bin to be empty.

The experimental [availability check](../formal/experimental/f0/frontend/v11_family/README.md#checking-availability)
can keep an owner to witness why a local request fails a subset test.
The `prove-cutoff` recipe tests exclusive allocation and a copy that
ignores existing owners.

For [deadlock freedom](../formal/experimental/f0/frontend/v11_family/README.md#when-every-choice-is-disabled),
the experimental checker can preserve every worker's view of availability
by keeping one owner of each value in a fixed resource domain. The
`prove-cutoff` recipe also tests a copy with no way to release a seat.

For experimental requests, syntax errors exit 2. Invalid input, checker
errors or evidence mismatch exit 150. A reachable violation with a witness
exits 1. An incomplete proof exits 15 with the blocking obligation, missing
domain or limit. Failed induction alone proves no violation. Only a complete,
nonvacuous proof of all requested duties across the requested domain exits 0.
No silent backend switch, fixed fallback or success from `expect` alone.

### Which atom list varies (approved 26 December 2026)

Exactly one file must have the entry path. The requested model in that
file must give the type exactly one direct, nonempty list of free atoms.
An imported or inherited list alone does not qualify. Only the direct list
changes. The complete graph stays in the claim, including all imported
models and their original lists. For example, resizing the cache to N
addresses leaves the imported memory model's three addresses intact.
Its spec sees N through the cache's `type Adr = Adr` argument.

At every positive size the graph must load and satisfy the same safety
claim with the same scope, constraints, pending requests and deadlock
setting. Substituting the original list recovers the exact source graph.

### Free atom names (approved 26 December 2026)

For every positive count, the experimental kernel claim covers **every
distinct list of free names** of that length. A name must avoid builtins,
atoms of other types in the entry file, and the names the root linker
reserves for atoms. These are the visible declaration keys (including
constructors, specs, models and opened names) and import aliases. For example,
`main` names a spec in `voucher_life_cycle`, so it cannot name a voucher.
An unopened spec in another file reserves no name in the entry file.

[`FamilyStatementV11`](../formal/experimental/f0/frontend/v11_family/FamilyStatementV11.lean)
computes these exclusions from the original source and imports, before
substituting any atoms. `exists_fresh` supplies names at every size.
`FamilyClaim` still requires the original list to be free and covers the
source as written (`at_source`). Every allowed renaming must load and satisfy
the claim. One failed load under free names blocks the proof. Passing the
linker's name checks alone earns no proof or corpus credit.

## Four separate reports

| Measure | Evidence on 25 December | Limit |
|---|---|---|
| Language | [Reader study](research/2026-12-25-language-gaps.md) read 287/294 models and interpreted 80/155 temporal requests. | Track checked verdicts on Rust-accepted features and combinations. Reading alone earns none. |
| Fixed requests | [Hosted run](https://github.com/vrai-lang/vrai/actions/runs/51806873653) reported 81 Full, 3 Full constrained, 58 projected, 58 refuted, 7 assumptions checked and 87 unverified. | One Full result failed a ledger check. Projection leaves duties open. Assumptions prove no state safety. |
| Automatic discovery | 29 Full induction outputs, 28 exported candidates. [Separate record count](../formal/experimental/f0/frontend/ledger/general_history.tsv) **provisional 7/294** Full with origin and form checks. | [The control suite failed on main](https://github.com/vrai-lang/vrai/actions/runs/51829658254/job/160244674795) after [#764](https://github.com/vrai-lang/vrai/pull/764) changed start handling. Investigation open. Recheck symbolic and listed starts. Report inferred clauses separately. |
| Families | Count once per checked source family, parameter domain and claim, with its label. Zero such routes in the measured f0 CLI. | Hand proofs and parked drivers show feasibility separately. |

[Automatic coverage](../AGENTS.md#count-automatic-coverage) uses source and imports under one policy.
Declared invariants are inputs. External hints, identity-based tuning and custom Lean earn no automatic credit.
Checked refutations count regardless of route. The [unsigned statements](../formal/experimental/f0/frontend/review_v11/README.md)
concern decoded graphs. Observed Rust agreement proves no translation theorem.

For fixed requests, the [experimental form audit](../formal/experimental/f0/frontend/v11_sym/README.md#the-branches)
allows a single comparison required by the deterministic part of a step to show that a successor exists.
The question must match the source comparison or its complement before any witness choice.
A stricter threshold, a guard selected by the witness, and a chain of comparisons receive no such credit.
A change to the judge requires fresh records.

## f0 language order (accepted 25 December 2026)

Each lane works down its list. Require a checked example, a failing control
and accurate omissions. Exhausting a budget stays inconclusive.

1. **State and step semantics.** Finite replay and fixed-instance induction
   cover safety, faults, deadlock, changing steps and plain refinement.
   The experimental driver can try the existing induction rule for state and step
   safety with `step_constraints`. Even the first excluded destination owes
   safety. Starts see only state constraints. See the `step_constraints` group
   of `just exercise-some` in the frontend CLI.
   For a guarded map update that disables the selected key, the experimental
   [source command](../formal/experimental/f0/frontend/cli/README.md#symbolic-proofs)
   can keep the writes symbolic across transitions. With local moves and a collective
   reset it can also check a step property by induction. Both rules use the
   declared finite domain. The CLI group `key_replay` checks the source claim
   and the rejection of altered evidence. This adds no proof form to the ledger.
   First check [escrow](../spock/examples/escrow_ghost.spock) conservation and refute the leak without `expect`.
   Then check constrained properties. With only 0→1 and a constraint admitting
   only 0, catch a boundary invariant failure and deny progress to 1.
   Next cover library methods absent from the corpus with paired true and false
   `Option` and `Result` examples. Reject a bad refinement map.
   [Experimental induction after composition](../formal/experimental/f0/frontend/v11_sym/composed/README.md)
   covers source models that require generic copies or effect handlers.
   It checks placement against the original graph and imports. This separate
   replay issues no CLI receipt and adds no coverage points.
2. **Temporal semantics.** Fair liveness and fair refinement use finite graphs.
   A declared ranking can give a projection. Past properties can use history induction
   above the replay cap. Deadlines still require finite replay.
   In the [approved order](#approved-on-25-december-2026), test branching
   (13 requests on 11 projected models) by proving recovery is possible and
   refuting inevitability in [recovery routes](../spock/examples/recovery_routes.spock).
   For [experimental fair reachability](../formal/experimental/f0/frontend/v11_branch/symbolic/README.md),
   require a fair continuation from the hit itself. Only the prefix consumes
   the change bound. This separate property claim awaits approval.
   For probability (8 requests on 5 projected models), distinguish the fair
   coin from scheduler refusal in [retry delivery](../spock/examples/retry_delivery.spock).
   For finite property binders, expand the source domains and retain the
   original property position. A positive claim needs every conjunct. For
   one-state recurrence and response, the experimental behavior checker can
   check the body of each outer `always` from every reachable state. All
   conjuncts share the property's arc budget and the full source fairness.
   A response product can group states by their predicates and the fairness
   clause that forces progress toward the reply. Only search uses the groups.
   The kernel checks the proposed assignment on every concrete state and step.
   A counterexample must replay the loop under the same expanded fairness.
   See the experimental CLI groups `bound_properties` and `fair_response_quotient`
   in `just exercise-some`. [The corpus breakdown](research/2026-12-26-projected-proofs.md)
   separates reader gaps from missing certificates.
   For eventualities under expanded fairness, the experimental selector can
   search a smaller graph when every cycle is a stutter. The kernel checks
   each start and every concrete transition, including stutters, and a fair
   continuation from every reachable state. The `layered_behavior` group of
   `just exercise-some` removes one fairness instance and checks that a
   stuttering run can then defeat the property.
   Then cover quantified and two-state formulas together in `hour_clock::live`.
   Reject a skipped time and a history proof missing a stutter.
   The [family fairness experiment](../formal/experimental/f0/frontend/v11_twostate/README.md#quantified-properties-under-family-fairness)
   checks each quantified property under every instance of the model's fairness.
   It gives individual property results outside the CLI.

## Order for proofs across sizes (accepted 25 December 2026)

The [census](research/2026-12-25-family-census.md) identifies 194 candidates in 127 files.
Of these, 94 need at least three extra rule groups. These estimates cannot predict wins.

1. **Numbers and participants.** The [hand-written stock proofs](../formal/experimental/f0/parametric/README.md)
   already establish conservation for every nonnegative signed 64-bit starting stock.
   Without credit, reserving then canceling loses one unit for every positive stock
   in that range. Reproduce both results through the shared driver without
   stock-specific Lean. For `tcommit`, prove loading,
   nonempty starts, preservation and definedness with symbolic maps and quantified guards.
   At N = 3 derive f0’s [`SourceStatementV11.Claim`](../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean)
   on the unchanged graph. Removing `can_commit()` must fail preservation at two.
2. **Transfer before widening.** Prove [`two_phase_btm`](../spock/specs/two_phase_btm.spock)
   consistency across positive manager counts with failure flags fixed and
   author strengthening as needed. Remove `self.tm_state == Commit` from `rs`
   and catch mixed decisions at two. Keep deadlock and fairness duties visible.
3. **Enabledness and progress.** Prove [barrier](../spock/specs/barrier.spock) steps and
   freedom from deadlock across admitted counts, then [coffee can](../spock/specs/coffee_can.spock)
   over a stated overflow-safe domain. Check fair continuation, persistence,
   nonincrease and strict fair descent. Reject a blocked last worker and a constant rank.
4. **Collections, data and shape.** Add counting, choice, sequences, then
   refinement and message sets. Add a delivery test to `fifo` that catches duplicates.
   Reject a wrong map in `voucher_transaction`. Combine quantifiers and quorum intersection
   in `voting`, then graph, sum and ring rules in `echo`, `ewd998` and `token_ring`.
   Reject weakened topology or threshold assumptions.

Authors supply `inductive` and `rankings` in source. Require each hosted pilot proof
within **600 CPU seconds and 8,000 MB** without increasing heartbeat limits
or adding model-specific Lean. Enumeration inside a proof follows
[the rule above](#approved-on-25-december-2026). Apply the [installed driver gates](../AGENTS.md#graduate-proof-capabilities-through-the-driver)
before graduation, including automatic selection and independent reuse.

## Prior work and restart conditions

Searches for `tcommit`, `every size`, `parameterized` and `liveness` covered
unmerged commit messages and diffs, open PRs, issue comments, parked and
shortcut labels and research notes. The material findings follow.

* [Parked 20 December](https://github.com/vrai-lang/vrai/issues/576#issuecomment-7892546069).
  `7f27bcb34` relies on Pipeline and disables deadlock for `tcommit`.
  Recover only the proof structure at the f0 binding. [`origin/codex/every-n-2pc`](https://github.com/vrai-lang/vrai/issues/574)
  certified original and strengthened cases at `9753c3c1a`. Retain the [generator’s deadlock failure](F0029-evidence-producing-elaboration.md#scope-of-every-n-certification).
* [Translation B1](../formal/experimental/b1rules/README.md) merged in [#766](https://github.com/vrai-lang/vrai/pull/766)
  and [#767](https://github.com/vrai-lang/vrai/pull/767). Three programs have transition agreement.
  Resume [#248](F0028-translation-completeness-plan.md) when plain records have an
  independent validity test, #249 when constants, bounds and assumptions cover faults before init.
* Once the family statement and three-manager bridge exist, submit claims, axioms and
  dependencies for [#577](https://github.com/vrai-lang/vrai/issues/577) human review.
  [Receipts](https://github.com/vrai-lang/vrai/pull/629), [issuance](https://github.com/vrai-lang/vrai/pull/630)
  and [installation](https://github.com/vrai-lang/vrai/pull/638) need a reviewed statement and driver consumer.
* Retry [`v11_progress/auto`](../formal/experimental/f0/frontend/v11_progress/auto/README.md)
  when safety rules supply a missing invariant. Audit progress once source-only Full
  closes a temporal omission and safety passes the form audit. Expand [discovery](https://github.com/vrai-lang/vrai/issues/667)
  when a blind test isolates invariant search. Closed [#160](https://github.com/vrai-lang/vrai/issues/160)
  and [#161](https://github.com/vrai-lang/vrai/issues/161) keep their [return tests](research/removed.md#items).
* Revisit [Lasso](https://github.com/vrai-lang/vrai/issues/599) for a measured temporal gap
  and [Veil](https://github.com/vrai-lang/vrai/issues/600) for executable correspondence.
  Recover [past](https://github.com/vrai-lang/vrai/pull/407) and [symmetry](https://github.com/vrai-lang/vrai/pull/397)
  controls when extending those features.
* [Experimental conditional recurrence](../formal/experimental/f0/frontend/v11_recurrence)
  uses a local check over a finite safety closure when every change on a suffix
  must satisfy a family of action predicates. It requires a fair extension from
  each reachable state. The implication can hold with an impossible antecedent.
  The experimental driver reports the condition and occurrence in both
  result and receipt. Premise evidence is separate (`unknown` by default,
  `witnessed` by a checked fair run or `impossible` by checked exclusion
  including goals). This gives no unconditional convergence or nonvacuity
  result. The unsigned statement leaves the ledger unchanged.
* [Experimental quantified response](../formal/experimental/f0/frontend/v11_response)
  keeps each reply pending even after the trigger stops holding. The kernel
  checks emptiness on all moves that keep it pending, including stutters.
  Its draft statement remains outside the driver and the ledger.
  The experimental [constrained driver](../formal/experimental/f0/frontend/v11_confined)
  uses the pending search for atomic replies and persistence on large safety tables.
  For `always(A ==> always(B))` it checks B from every trigger onward,
  including admitted successors where A no longer holds.
  It checks every instance and fair continuation under `ConfinedStatementV11.Claim`.
* [Experimental local progress](../formal/experimental/f0/frontend/v11_local_progress)
  proves the existing `SafeQ` statement for persistence and replies forced by
  the first change. It checks every judged duty on the same safety table.
  The certificate is outside the driver and uncounted pending approval.
* [Experimental direct response](../formal/experimental/f0/frontend/v11_direct_response)
  uses a fixed fairness clause for each quantified reply. If the goal is
  false, the action must be enabled and all its changes must answer. This
  alternative certificate for quantified response is also uncounted.
* [Experimental stabilization](../formal/experimental/f0/frontend/v11_stabilization)
  checks quantified eventual stability when all admitted changes lower
  a finite rank. Every state allowing fair stutter must satisfy every
  instance. This draft statement and certificate are uncounted.

## Experimental state checks for `inductive` (pending approval)

[The unsigned claim](../formal/experimental/f0/frontend/statement_v11/InductiveStatementV11.lean)
checks the engine's combined list of state predicates, including predicates
declared only in `inductive`. This can remove one omission from a request.
It gives no credit for proving that the list alone is inductive. Keep the
change out of automatic totals until Josh approves the scope.

When bounded search reports only that it exceeded the state cap, the
[experimental checker](../formal/experimental/f0/frontend/cli/README.md#symbolic-proofs)
tries an explicit induction argument before discovery. Bounds that follow
from the declared predicates can help the proof. The kernel still checks
those bounds at starts and steps and checks the original assertions.
An unresolved refinement or ranking remains open.

## Experimental checks of hidden actions (pending approval)

[The unsigned role declaration](../formal/experimental/f0/frontend/statement_v11/HiddenStatementV11.lean)
records which actions are hidden from logs and checks that `next` calls them
directly or indirectly. Ordinary state checks retain all of these transitions.
A full result here says nothing about a log. Removing the `hidden` omission
requires Josh's approval before it counts toward coverage.

## PROPOSED hosted replay budgets

For hosted trials at 10,000 and 100,000 states, allow 1,800 and 10,800 CPU seconds respectively,
with 8,000 MB per process and 15,000 MB across the job. Trials peaked at
9,116 CPU seconds and 14,344 MB on different models. A state count cannot
guarantee completion.

## Shortcuts

Deliberately deferred work. Each has an open issue labeled `shortcut`.

- [#800](https://github.com/vrai-lang/vrai/issues/800): nothing compares Spock and f0 verdicts past the set and map size limits.
- [#822](https://github.com/vrai-lang/vrai/issues/822): when one probability question of a model fails, the CLI leaves those that hold open (2 of the 8 requests).
- [#837](https://github.com/vrai-lang/vrai/issues/837): the experimental CLI and corpus runner accept [history induction](../formal/experimental/f0/frontend/v11_past/README.md#experimental-induction) above the replay cap only for full proofs of past properties. The proof form audit does not follow history certificates, so these proofs earn no automatic coverage credit.
- [#888](https://github.com/vrai-lang/vrai/issues/888): `coffee_can` at every bean count omits fairness and both eventualities.
