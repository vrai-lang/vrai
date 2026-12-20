# F0029 proof generation cost on the admission cohort

The [admission survey](f0029-capability-admission.md) recorded exit 150
on each of the three inputs below. With the source bytes unchanged,
each now passes the kernel checks for production safety at every positive
size and at the original anchor. The independent statement audit checked
`Generated.everyPositive` and `Generated.originalVerdict`. The 75 distinct
axiom reports per run used only `propext`, `Classical.choice` and
`Quot.sound`.

## Marginal cost

Each requested repair added **one line to one existing Lean file** in
`5e04d4690`. None required a new derivation, model-specific proof,
admission change or different endpoint. The first two direct runs
preceded the inequality edit. The third included all three rules.

| Input | Added synthesis alternative | Changed module time | Full proof time |
| --- | --- | ---: | ---: |
| `set-clear` | `FamilyActions` uses contextual `emptySet` on assignment | 7.04 s | 102.34 s |
| `init-set` | `FamilyInit` records the element type inside `Replay.singleton` | 5.43 s | 118.31 s |
| `inequality` | `DerivedTerms` applies `different_term` to the recorded operands | 1.34 s | 99.54 s |
| `cabinet` | `RecordStep` combines actor choices using `exists_or` | 1.15 s | 105.07 s |

Times sum guarded Lean wall time for the relevant module or all 51
sequential invocations, including the endpoint audit. The inequality
rule is used in `DerivedMoves`, the previously failing phase, which took
20.56 s. These observations measure the work to check each proof.
The earlier attempts stopped before completing, so they provide no
successful baseline for estimating incremental latency. Peak per-process
memory across these runs was 1.30 GiB.

The fourth line was a separate progress repair in `1a7a66592`. Across
the milestone from `e5de65c1d` to `040d36ae1`, installation, fixtures,
controls and measurement accounted for another 382 additions and 14
deletions in eight files under `formal/experimental/f0029/installed`.
This includes the 45-line example and 39 lines of generic control proofs.

## Combined example and new failure

[Cabinet](../../formal/experimental/f0029/installed/cabinet.spock) was
written from scratch for development. It is outside the 108 probes and
was not a sealed independent-author trial. A factory seal starts intact.
Pulling any shut drawer opens it and clears the seals. Pushing an open
drawer shuts it. An intact factory seal implies every drawer is shut.

On the first run both preservation goals closed. Progress remained open
on the disjunction of two existentially quantified guards, one for each
move. For a positive carrier, choose a drawer. Either its position is
open or it differs from open. Rewriting the disjunction with Lean's
`exists_or` lets the existing witness tactic use that drawer for either
alternative. The earlier general progress search is still available
when this sufficient condition fails. The example and its deadlock
policy stayed unchanged. Both production endpoints then passed.

All seven earlier successes also passed through the changed progress
phase. The first five stages for each input took 47.58 s in total,
including 7.65 s in `ParametricStep` across the seven inputs. This
check ends before production translation and receipt issuance.

Two direct finite kernel checks at the three-drawer anchor took 1.29 s
each, including candidate generation. Retaining the seal on a pull
violated `State::intact` at occurrence and slot zero after one step.
Changing `!=` to `==` blocked both actions initially. The generic
[`RuleControls`](../../formal/experimental/f0029/installed/RuleControls.lean)
checks took 0.59 s. They distinguish an empty set from a singleton,
distinguish dropped negation and a duplicated operand, and prove that
inequality propagates a fault in either operand for arbitrary production
evaluation environments.

## Installed acceptance

The experimental driver is the consumer. In the installed subproject,
`rule-baseline` checks the three archived rejection sites, all seven
previous successes and both sets of template pins. The `accept` scope
of `rule-test` requires fresh installed receipts for all ten inputs plus
the cabinet, the two exact finite diagnoses, and exit 150 without a
receipt or fallback after withdrawing each repaired rule independently.
It requires identical artifacts and conclusions on the earlier successes,
including six production endpoints and the structural endpoint for
`bounded`. Each new proof must use the production endpoint.

The direct checks above do not count installed receipts. The host gate
and coordinated full survey supply those counts separately. The
`set-empty` query, `exists` and `set-subset` remain on the correspondence
backlog. Clearing a set exercises assignment. The emptiness query
requires a separate correspondence proof.
