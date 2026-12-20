# Experimental record generator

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

Checkpoint 8 passed independent structural review. The isolated gate took
408 s with a reported peak of 1.7 GB, including builds, installation and
the separate kernel replays. The fresh installation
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

## Installed development comparison

The `installed` recipe in the challenge justfile ran from `467350569`
against the installation built at `d55cfdc06`. The checker, exporter and
CLI fingerprints match the barrier run. The baseline is the public
development cohort at `33c143177`. The `readings` comparison passed on
all five pairs of retained packets. Each command selected its strategy
automatically in one attempt. The source bytes, graphs, declared and
mandatory outcomes, certification assumptions and proof artifacts matched.

* Publish and bounded publish both certified `recorded` at every positive
  worker count with deadlock checking. Only bounded publish has a generated
  check, the bound at slot zero before the user request.
* Unchanged tcommit certified `consistent` with deadlock checking disabled.
  It exercises the single-map generator. Strengthened prepared 2PC uses
  the record generator with deadlock checking enabled and requests
  `consistent`, `all_prepared`, `decision` and `votes` in that order.
  Both cover every positive manager count and retain the three-manager
  anchor.
* Premature commit still produced a one-step finite violation of
  `State::all_prepared`, occurrence 1, slot 1, at the three-manager anchor.

Values are baseline → current. Step time is the `ParametricStep` phase
within verification. The finite replay has no induction step.

| Input | Elapsed s | Verifier s | Step s | Verifier peak MiB | Current receipt prefix |
| --- | ---: | ---: | ---: | ---: | --- |
| Publish | 37.07 → 34.14 | 15.40 → 13.14 | 1.36 → 1.07 | 1035.0 → 1060.4 | `a08892a5034f` |
| Bounded publish | 32.69 → 30.53 | 12.15 → 11.75 | 1.05 → 0.95 | 1060.0 → 1036.4 | `5d1d0b8ee974` |
| Tcommit | 46.86 → 35.22 | 19.80 → 13.64 | 2.06 → 1.25 | 1122.0 → 1117.5 | `d7a9e407c611` |
| Prepared | 87.43 → 81.41 | 40.41 → 34.45 | 2.66 → 2.69 | 1723.0 → 1727.7 | `9dc749f3e9a2` |
| Premature | 4.69 → 4.51 | 2.66 → 2.67 | n/a | 993.6 → 998.7 | `4f8c87f7c63c` |

Summing unrounded times, the five commands took 208.75 → 185.80 s
including 90.42 → 75.66 s of verification. The largest per-input peak
increase was 25.5 MiB on publish. Prepared remained the largest proof,
with a 4.7 MiB peak increase and 0.03 s more step time. Premature replay
verification rose by 0.01 s. These are single observations with different
tool builds and uncontrolled host load. They establish preservation of
the measured guarantees but cannot isolate a speedup from the generator.

## Distinguishing deadlock from an invariant violation

The `deadlock` recipe changes only the guard on `start`. Every peer must
be booted and still Cold. Booting changes the peer's seat to Run, so
the last boot disables all moves. The two original requests and the
deadlock policy stay in place.

In a direct guarded run the seven preservation obligations closed and
the only open goal in `ParametricStep` was `live`. The finite search
returned the three states from initialization through the two boots.
`Blocked.reached` checks that exact candidate and proves the final
successor list is empty and fault-free with deadlock checking enabled.
`Blocked.predicatesHold` closes a set of four states, including both
orders of booting. At every reachable two-peer state both observations
are true and evaluating the step does not fault. The deadlock therefore
refutes the mandatory progress check even though the predicates hold.
This diagnosis applies at the anchor. An open family goal alone cannot
establish it.

The direct search and finite verification took 3.16 s combined, with
877.9 MiB peak. The row definitions and additional proof took 3.60 s
with 815.3 MiB peak. The three axiom reports used the same standard
axioms. The installed gate separately requires an incomplete family
result without a certificate and a certified deadlock at the anchor.

## Checking whether the actor must vary

The `variation` recipe takes the host directory, author file, SHA-256,
model and carrier. It checks the bytes and installed automatic family
certificate before looking for two reachable states whose enabled actor
sets are nonempty and disjoint. `ProgressWitness` restricts the outer
primary choice in each alternative to a single index. A global move
counts for every index. Search proposes paths from the first 1,024
states. The kernel checks both paths and the disjointness calculation
against the selected source. Failure to find a pair gives no evidence
of changing actors.

As a development control the barrier yields singleton sets {0} and {1}
after one boot each. Checking the witness took 2.55 s with 1203.0 MiB
peak and one standard axiom report. Publish fails the witness test
because every worker can move. These controls do not supply an
independently authored case.

## Handwritten obligations

The installed path consumes the model, carrier and user requests. On the
barrier the author supplies the protocol invariant and a strengthening
relating the booted set, seats and phase. The generator supplies the enum
restrictions, representation, initialization, checks, preservation and
progress proofs. There is no handwritten actor index, target expression
or per-family Lean proof in that path. The exact trace expectations and
four-state closure above are handwritten test oracles only.

The proof still depends on the supported record layout, expressible
guards and updates, and an inductive collection of supplied predicates.
It does not infer arbitrary relationships between sets and tables.
The installed proof establishes structural safety with production request
agreement. Production translation and outcome agreement for a new family
remain separate proof obligations. The existing production theorems for
the development families are outside this gate.
