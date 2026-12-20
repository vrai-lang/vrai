# Experimental record generator, checkpoint 8

The [#576 challenge](https://github.com/vrai-lang/vrai/issues/576) remains
**FAIL**. The disclosed inputs are development regressions. Their original
bytes are pinned by the `fixtures` recipe. This work does not establish
generality on a fresh independent protocol.

## What changed

For a record with a leading atom table and scalar or set columns,
`RecordGenerator` now proposes a domain predicate for the table values
and scalar columns that have an unambiguous nullary variant declaration.
Shape alone is insufficient. A Boolean payload can lower to the same
shape as a nullary constructor. In particular, treating the coordinator
in prepared 2PC as a nullary enum would exclude `Done { committed: true }`.
The proposal skips that bound for payload variants. Set contents still
depend on the supplied checks.

* `Record.start` requires the initial table and row to satisfy the proposed
  domain and the user invariant. `Record.advance` requires the joint fact
  for every successor and fault freedom across all branches. `Record.Reads`
  keeps the original ordered observations separate from the domain proof.
* `Record.Offers.actor` turns a proof for each indexed offer into a sufficient
  progress condition that some index satisfies its guard. The witness may
  depend on the state. The generated tactic can use positivity for an
  unrestricted actor or derive a contradiction from all offers being
  blocked. An unclosed goal still fails the proof.

The three shared files changed by 92 additions and 35 deletions relative
to `b480220ca`. The publish sample supplies the new representation witness.
The installed driver uses the existing automatic selector, phase order and
checker. No model-specific Lean is part of either proof path. The modules
in `formal/experimental/f0029/generator` only test the results.

## Evidence and boundary

The safe barrier discharges seven return obligations and progress with
the original deadlock policy and requests `State::property`, then
`State::strengthening`. `DriverUniversal.agreedEverySize` gives structural
safety and production request agreement for every positive peer count.
There is no new production `ElabSafe` theorem. Publish, bounded publish
and strengthened prepared 2PC also compiled through that shared endpoint.

The mutant's family proof leaves open goals. The required positive
evidence of failure comes from fixed-instance search at two peers.
`FiniteVerify.verified` checks the generated path. `BarrierViolation.lean`
then proves the exact search output has `Checked.Violation` at occurrence 0,
slot 0. Starting at init, peer 1 boots, peer 2 boots, gathering starts,
peer 1 arrives and the barrier opens with peer 2 still running. The final
observations are false and true respectively. The safe model only permits
peer 2 to arrive at that point.

The local direct guarded runs reused compiled dependencies. Times sum
the wrapper's leaf wall times. Peak is the largest individual process.

| Local check | Seconds | Peak GiB | Axiom reports |
| --- | ---: | ---: | ---: |
| Safe probe through DriverUniversal | 29.33 | 1.28 | 17 |
| Mutant DriverGenerate and FiniteVerify | 3.19 | 0.93 | 1 |
| Actor and safe anchor controls | 4.74 | 1.17 | 10 |
| Mutant trace and corruption controls | 3.76 | 0.90 | 3 |

All 31 reports used only `propext`, `Classical.choice` and `Quot.sound`.
Controls cover fixed and blocked actors, a bad second return, mixed
success and fault, malformed phase and seat, a same-length trace with
a stutter replacing the arrival, and redirection to the strengthening.
Four Python tests exercised subject and diagnosis mismatches on actual
proof outputs.

## Host acceptance

From a clean isolated checkout run
`just --justfile formal/experimental/f0029/generator/justfile acceptance`.
It creates a fresh private installation and retains both CLI outputs.
It requires automatic parametric certification for the safe family and
automatic finite certification of the mutant violation. The gate checks
the receipt packets against the source exports, rebuilds the safe proof,
and replays the exact mutant candidate from the CLI without searching again.
Refusal, a missing certificate or an incorrect trace fails the gate.

## Installed pair at d55cfdc06

Checkpoint 8 passed independent structural review. The fresh installation
selected parametric induction for the safe family (exit 0) and finite
replay for the mutant anchor (exit 1). Each command made one attempt.
The retained command and verification times measure different work.
Elapsed time includes proposal and verification. The verifier columns
sum the kernel phases and report the largest phase peak.

| Input | Elapsed s | Verifier s | Verifier peak MiB | Receipt prefix |
| --- | ---: | ---: | ---: | --- |
| safe | 71.49 | 30.49 | 1312.6 | `c78266e36b69` |
| mutant | 4.66 | 2.55 | 948.3 | `c58cbfdbccd5` |

The `readings` recipe reads the saved packets and CLI reports without
launching the installations. With a second results directory it compares
the same source bytes, graph, domain, mandatory and declared outcomes,
certification assumptions, conclusions and artifacts across invocations.
Production correspondence and any new blind trial remain separate decisions.
