# F0030. What a Spock proof covers

Status: Draft

25 December 2026

Give Vrai a model, a claim and, when needed, an invariant. Get a checked
proof, a checked counterexample or a reason the check stopped. A proof for
three managers can avoid listing states and still tell us nothing about four.

**What varies | What is proved | Who supplies the invariant**

Every positive manager count, other inputs fixed | transaction consistency and fault freedom | the author supplies [`State::consistent`](../spock/specs/tcommit.spock).

## Decisions approved on 25 December 2026

* Only the experimental **f0** source checker counts for [language support](F0019-surface-semantics.md).
  Require semantics and a checked route for the requested combination.
  Translation alone leaves [totality and preservation](F0028-translation-completeness-plan.md) separate.
* A recognized test-only setting that f0 cannot evaluate may be omitted
  by name and occurrence only with a partial (`verified-projected`) result. Never use `expect` as
  evidence. Unknown semantics cannot be silently dropped.
* Match Rust under constraints. [Safety parts](../spock/crates/spock_engine/src/properties.rs)
  still check excluded starts, boundary successors and changing steps as
  applicable. [Liveness](research/temporal-obligations.md) uses admitted paths
  plus stuttering. Check enabledness on the raw action and occurrence on
  admitted pairs. Require an admitted start and a fair extension from each
  reachable state for a positive liveness verdict. Label the result constrained.
* Enable `experimental-ghost-carriers` only in the experimental build. Check both
  [escrow cases](../spock/examples/escrow_ghost.spock). This grants no
  [history cover](F0027-history-cover-goals.md) verdict.
* After **full measurement and review**, raise the replayed-state cap
  from 2,000 to 10,000, with 100,000 opt-in. Keep temporal and memory
  limits separate. The [trials](research/2026-12-25-finite-cap.md) are incomplete. This document changes no defaults.

## Four separate reports

| Measure | Evidence on 25 December | What it misses |
|---|---|---|
| Language | [Reader study](research/2026-12-25-language-gaps.md) read 287/294 models and gave 80/155 temporal requests a meaning. Track accepted features and combinations with verdicts. | Reads alone and corpus frequency cannot establish support. Resource exhaustion stays unknown. |
| Fixed requests | [Hosted run](https://github.com/vrai-lang/vrai/actions/runs/51806873653) reported 81 Full, 3 Full constrained, 58 projected, 58 refuted, 7 assumptions checked and 87 unverified. | One Full result failed a ledger check. Projection leaves named duties open. Assumptions prove no state safety. |
| Automatic discovery | 29 Full induction outputs, 28 exported candidates. A [separate run](../formal/experimental/f0/frontend/ledger/general_history.tsv) credited 7/294 Full proofs under one policy with verified origin and a passing form audit against listing states. | Discovery alone is unmeasured. Report proofs needing inferred clauses separately. |
| Families | Count a source theorem once per family, domain and claim. Name assumptions and author input. Zero such routes in the measured f0 CLI. | A hand proof or parked driver demonstrates feasibility outside that count. A family need not cover every claim. |

[Automatic coverage](../AGENTS.md#count-automatic-coverage) uses only source and imports under one policy.
Source declarations are inputs. External hints, identity-based tuning and
hand-written Lean earn no automatic credit. Checked refutations count regardless
of search method. The [f0 statements](../formal/experimental/f0/frontend/review_v11/README.md)
are unsigned. They concern decoded source graphs. Agreement with Rust on
observed runs supplies no theorem about its execution.

## Claim boundaries today

| Claim | Strongest relevant f0 route and remaining boundary |
|---|---|
| Safety, execution faults, deadlock | Finite replay or fixed-instance induction. Establish an admitted start and, where required, an enabled move or terminal state. An exhausted search is inconclusive. |
| Step and refinement | Check changing steps, mapped starts and abstract moves or allowed stutter. Symbolic rules cover plain obligations. Fair refinement still needs separate temporal evidence. |
| Fair liveness | Infinite behaviors over a finite graph. One declared ranking can yield a projection. [Progress rules](../formal/experimental/f0/frontend/v11_progress/README.md) remain separate. |
| Past and deadlines | Finite history and deadline checks for supported formulas. Preserve stutters when updating history. |
| Branching and probability | 21 requests on 16 projected models still open. A nondeterministic choice alone gives no probability bound. |

## PROPOSED order for proofs across sizes

The [census](research/2026-12-25-family-census.md) identifies 194 candidates in
127 files. Axes overlap. Numbers (103), interchangeable participants (113),
ordered participants (23), growing collections (75), data (49), quorums (20)
and graphs (15) need explicit rules. Record and message layouts stay fixed even when message sets grow. The 94 with three or more extra rule groups show why these counts cannot forecast wins.

Authors provide strengthening in `inductive` and ranks in `rankings`. Vrai
selects a route and checks every obligation. No extra assumptions may be implicit.

1. **Bind the family and check author invariants.** Recover [stock](../formal/experimental/f0/parametric/README.md)
   for every admitted starting value and transaction commit for every positive
   manager count. Use symbolic maps and quantified guards. Prove successful loading,
   initialization, preservation, definedness and the claim for every admitted input. Restore the original graph at three.
   Removing `can_commit()` must fail preservation at two.
   Stop if the proof depends on enumerating sizes or on custom Lean.
2. **Prove enabledness and progress.** Try [barrier](../spock/specs/barrier.spock)
   for every admitted worker count, including its step property. Then check an
   author rank for [coffee can](../spock/specs/coffee_can.spock) over an explicit
   overflow-safe domain. Require fair continuation, persistence, nonincrease
   and strict fair descent. Reject a blocked last worker and a constant rank.
   This tests deadlock before the harder liveness step. The census estimates
   28 candidates at the base and 54 with both additions.
3. **Grow collections and data.** Add cardinality, choice and sequences,
   then refinement and message sets. Check counts through updates in
   `barriers`, queue order in `fifo` and mapped steps in `voucher_transaction`.
   Reject a duplicated element or a wrong map. Quantify over payloads separately.
4. **Combine rules for structure.** Try recursion, arithmetic and alternating
   quantifiers with quorum intersection in `voting`, then graph paths, sums
   and ring neighbors in `echo`, `ewd998` and `token_ring`. Require an explicit
   topology or threshold hypothesis and a failing weakened version. Reassess
   history, branching and probability across sizes against actual requests.

For each capability apply the [installed driver criteria](../AGENTS.md#graduate-proof-capabilities-through-the-driver).
Require automatic selection, an independent second model without custom Lean,
measured benefit, checked failures and distinct unsupported and budget outcomes.
Keep language work independent of invariant discovery.

## Parked and closed work, proposed restart conditions

* [Parked 20 December](https://github.com/vrai-lang/vrai/issues/576#issuecomment-7892546069).
  [`7f27bcb34`](https://github.com/vrai-lang/vrai/blob/7f27bcb347fde5f4e6840429b416e82eab80bf77/formal/experimental/f0029/FamilyCommitSafe.lean#L27-L39)
  proves safety for every positive manager count with deadlock disabled.
  The [restricted generator](F0029-evidence-producing-elaboration.md#scope-of-every-n-certification)
  also passed independent examples and missed a deadlock proof. Reuse
  the [generated proof](https://github.com/vrai-lang/vrai/blob/7f27bcb347fde5f4e6840429b416e82eab80bf77/formal/experimental/f0029/bridge/ReceiptRealized.lean#L24-L33)
  and [strengthened case](https://github.com/vrai-lang/vrai/blob/7f27bcb347fde5f4e6840429b416e82eab80bf77/docs/research/f0029-family-prepared.md)
  at the first f0 binding. Recheck frontend correspondence.
* Closed inference tasks [#160](https://github.com/vrai-lang/vrai/issues/160)
  and [#161](https://github.com/vrai-lang/vrai/issues/161) stay archived until
  [both return tests and negative controls](research/removed.md#items) pass.
  Archived liveness also needs the drain theorem. Keep bounded discovery.
  Expand [search](https://github.com/vrai-lang/vrai/issues/667) when a blind
  test isolates missing invariants after the checker accepts supplied ones.
* Resume [Lasso](https://github.com/vrai-lang/vrai/issues/599) for a measured
  temporal gap with semantic correspondence. Revisit [Veil and Velvet](https://github.com/vrai-lang/vrai/issues/600)
  for a driver needing executable correspondence. Reuse the [past](https://github.com/vrai-lang/vrai/pull/407)
  and [symmetry](https://github.com/vrai-lang/vrai/pull/397) controls when extending those f0 routes.
* Revisit [installed receipts](https://github.com/vrai-lang/vrai/pull/629),
  [issuance](https://github.com/vrai-lang/vrai/pull/630) and
  [installation](https://github.com/vrai-lang/vrai/pull/638) with a reviewed
  current statement and a driver consumer. Preserve their negative controls.

The results above came from searches for transaction commit, parameterized proofs
and liveness in research notes, unmerged changes, open PRs and issue discussions,
including parked and shortcut labels.

## Open decisions

* Should a family request explicitly select the varying binding and domain?
  For literal sizes, should the author first expose a parameter?
* Should safety plus fair liveness on the same corpus family remain the
  [acceptance test](https://github.com/vrai-lang/vrai/issues/517) before widening the rule set?
* Which time and memory budgets should the installed driver promise at each cap?
