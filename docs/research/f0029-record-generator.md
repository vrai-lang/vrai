# Experimental record generator

The [#576 challenge](https://github.com/vrai-lang/vrai/issues/576) remains
**FAIL**. The disclosed inputs are development regressions. Their original
bytes are pinned by the `fixtures` recipe. A separate first sealed run on
an independently authored canal lock **passed** with the same installed
record generator. The result is experimental structural safety.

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

The installed `deadlock` gate passed at `467350569`. Both commands used
the same source bytes and graph (`159654f8cb89`) with deadlock checking
enabled. Each made one automatic attempt.

| Domain | Exit and conclusion | Elapsed s | Command peak MiB | Verifier s |
| --- | --- | ---: | ---: | ---: |
| All positive peer counts | 15, open `RecordStep` goal `live` | 22.81 | 1286.8 | none |
| Two peers | 1, `required_violation` for deadlock | 5.57 | 876.8 | 2.99 |

The open family result carried no artifact, verifier result or receipt.
The anchor receipt (`4bddbb5c24c5`) refutes the mandatory deadlock check.
The CLI stops at failure. The evidence that both user predicates hold
even in the other reachable states comes from the separate closure proof.
Rechecking the actual CLI path and closure took 6.61 s across three
guarded leaves, with a largest peak of 876.7 MiB. All three printed
axiom reports used only `propext`, `Classical.choice` and `Quot.sound`.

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

## Independent variation, first sealed run

A fresh author received only the [guide](../../formal/experimental/f0029/generator/VariationAuthorGuide.md)
at `9771b6406`, had no repository access and ran no tools. The coordinator
sealed the submission, then ran `variation` once with the installation built
at `d55cfdc06`. No implementation, tactic, template, driver or witness
change was needed. The retained source matches the seal. The checker,
exporter and CLI fingerprints match the public cohort.

| Item | SHA-256 |
| --- | --- |
| Author guide | `3f2faf9255d6a4b5c3ecba1fa664ce81d7a6e5bf330a6e3906c6502172507ec3` |
| `variation.spock` | `e82112ec9e5979ea8a87b7a33c1b5c94619ebfa12139aa4027efe1feecef7312` |
| Verifier packet | `a2f18d6c98319fab390c87d2dbb458858a20213f865d6272d9d71e38422c159b` |

The installed driver chose parametric induction on its first attempt
for `lockage` over every positive number of `Boat` atoms. Exit 0 covered
initialization, type checks, deadlock freedom and the ordered requests
`State::property` and `State::strengthening`. There were no assumptions,
auxiliary induction predicates or generated prefix predicates.

The canal lock has one map from boats to three stages and one two-valued
gate mode. During unloading the property forbids simultaneous occupancy
of the chamber and the lower basin. During loading the strengthening
rules out boats in the upper reach. The latter excludes a symbolic
loading state with every boat above the lock, where neither entry nor
raising the lock would be possible. These two ordinary predicates are
the author's protocol-specific proof input. The shared generator handles
the three indexed moves and two global moves with five guarded return
obligations and one progress goal. The author supplied zero Lean terms,
actor witnesses or proof edits to the checker.

At the two-boat anchor, after `enter(skiff1)` only `skiff2` can enter.
After `enter(skiff2)` only `skiff1` can enter. In both cases the chamber
is only partly occupied and the lock is still loading. Neither global
move is enabled. The independent search over the staged packet found
both one-step paths. `Progress.changing` checked reachability and
disjoint nonempty actor sets in the kernel. Its diagnostic was
`(1, [0], 1, [1])` and its axiom report listed only `propext`,
`Classical.choice` and `Quot.sound`. The search consumed no author notes.

| Measurement | Seconds | Peak MiB |
| --- | ---: | ---: |
| Installed command including proposal and verification | 57.18 | 1234.0 |
| Ten verification phases within that command | 23.80 | 1231.6 |
| Induction step within verification | 1.89 | 1128.3 |
| Separate selection and actor check | 4.80 | 1152.5 |

Proposal took 29.86 s. The actor check used 2.53 s for selection and
2.28 s for the witness, summed before rounding. It ran after certification.
The two paths test the need for a state-dependent witness at the anchor.
Every-size progress follows from the induction proof.

## Handwritten obligations

| Contributor | Work on the barrier and its controls | Reuse on another supported input |
| --- | --- | --- |
| Protocol author | Supply the model, carrier, `property` and `strengthening`. The latter relates set membership, the seat map and the phase. | Supply an inductive collection of ordinary predicates. The generator does not discover arbitrary relations between fields. |
| Record generator | Derive the enum restrictions, reflect both observations, prove initialization and seven guarded returns, and discharge one progress goal. | Generate one preservation obligation per return, covering every possible actor. Only the progress proof can choose a witness. |
| Shared kernel proofs | Combine representation and observation proofs with induction, model evidence and production request agreement. | No per-input Lean edits, handwritten target terms, witness indices or protocol dispatch. The original policy and ordered requests stay in the result. |
| Regression authors | Specify the expected six-state failure, the blocked three-state path, the four-state closure and corruptions. | These checks run outside certification. The separate actor test searches for its own paths and verifies them against the selected source. |

The [author guide](../../formal/experimental/f0029/generator/VariationAuthorGuide.md)
gives the supported record layout and syntax. A legal input can still
leave an open goal. An incomplete attempt is neither a certificate nor
a counterexample.

### Production boundary

`structuralEverySize` identifies the checked input used by induction with
the input used by the generated model proof. The latter covers initial
outcomes, ordered successors, multiplicity, faults and predicate evaluation
for the emitted model. `agreedEverySize` adds production reader agreement.
The trust boundary includes CLI binding, the templates and verifier
installation, Surface export and quotation, and the stock Lean kernel.

For a new family the [production bridge](f0029-receipt-bridge.md) still
needs its template comparison and a proof of
[`Generated.Realized n`](../../formal/experimental/f0029/bridge/ReceiptGenerated.lean)
for every positive size. Production `Tr.accept` must succeed on the
resized graph and the resulting model must equal the specialized
candidate. The installed structural certificate alone supplies neither
fact. No family-specific translation proofs were rebuilt here and no
new production `ElabSafe` claim follows from these measurements.
