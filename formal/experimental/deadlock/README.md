# F0029 deadlock feasibility (#585 and #586)

Research probes only, based on `94bcd76a5`. No receipt or new CLI capability.
The installed driver still rejects enabled deadlock checking at Rust
`Inputs::load` and Lean `RustSearchLinks.align`.

## Conditional reach of a policy change

`just inventory INSTALL OUT` reads #586 at `9cd3e578f` (fetch
`claude/586-strict` first), selects the 16 current identities with only
that slice blocker, verifies every exported file against snapshot
`f43eaed74`, and regenerates graph and IR using the #553 installation.
`just gate OUT` stages the Lean module and an importing gate. Use the
installation's modules on LEAN_PATH. The diagnostic tests each layer
independently with the engine-linked flag pair, model and root. A probe
of Scope is a classification of that call, not evidence of execution.
The exits below are #586's historical Rust observations.

| Identity | Exit | Next barrier after the Rust slice |
|---|---:|---|
| effects/token_ring bag, fifo, lossy | 0 | Scope rejects units/files. F0029 production and F0020 check also fail. |
| quorum_rational supermajority_intersects | 0 | Plain check fails, unknown IR type Rational, Scope refuses set comprehension, F0029 fails. |
| die_hard die_hard | 12 | Scope declaration min |
| hanoi five_disks, three_disks | 12 | Scope set comprehension |
| key_value_store small | 0 | Scope declaration empty_store. A full cover also has 3,409,605 states in #586. |
| least_circular_substring small, medium | 0 | Scope declaration NIL and F0020 mismatch |
| lock two_procs | 0 | Scope frame spec and F0029 fails |
| missionaries_and_cannibals three_each | 12 | Scope declaration other |
| sliding_puzzles klotski | 12 | Scope declaration W, F0029 fails and F0020 mismatch |
| spanning mc | 12 | Scope declaration NBRS |
| two_phase three_rms | 0 | Plain, Scope, F0029 readiness and F0020 pass. RustSearchRows.fieldValue cannot read the state’s two sets (including messages). |
| two_phase_handshake mc | 0 | Same four checks pass. Four states with scalar fields. First closure candidate. |

Thus 14/16 have Scope refusals, including one plain-check failure.
The F0029 column tests model production, initialization and enabled
policy together. The lowering probe runs translation and F0020 against
exported IR, before comparing the actual executed IR. Ten historical
checks passed and six failed invariants. **None exited 11.** A separate
reachable deadlock is needed for a non-vacuous replay.

## Obligations before issuing anything

1. **Rust parent and inventory.** Keep explicit model and ordered options,
   frozen sources, full execution settings, actual IR and action table,
   nonce and retained child bytes. Keep other slice exclusions including
   terminal states and constraints. Derive Mandatory::Deadlock alongside
   Initialization and TypeChecks from the independently loaded model. Do
   not invent a predicate key. Preserve invariant order and generated slots.
2. **Observation and wire.** Extend observe.rs, packet.rs and the exact
   RustSearchPacket decoder together. Require exit 0 plus complete unique
   cover, 12 plus named invariant trace, or 11 plus a nonempty chronological
   deadlock trace with matching origin, no predicate name and no cover.
   Reject mixed, cached, partial or substituted data at the Rust custody
   boundary. Bind the exact mandatory list in Observed and the kernel checks.
3. **Alignment.** Keep Scope.Bound and engine mode. Scope.bound_deadlock
   records absent default true versus explicit value and span. Require
   agreement of that binding, the independent frame, Tr.deadlockOf,
   translated model, executed IR, F0029 model and mandatory inventory.
   Keep all other align restrictions, including absence of terminal
   predicates. Existing align requires all four flags off.
4. **Closure.** Reuse CertifiedRun.cover_ok and safe (row requires a
   successful nonempty expansion when enabled without a terminal),
   Lowering.checkLowering_sound for SafeC, SameRows, ordered tree,
   Finite.certify, SourceSem.checkSafe and Outcome.source_closure.
   Preserve raw candidates, exact counts, generated checks and every
   successor. A self-loop counts. Fault or incomplete expansion must fail.
5. **Deadlock.** Extend the invariant-specific RustSearchIR.Path endpoint
   to require a well-typed final row with all predicates true, no terminal,
   enabled policy and successors exactly .ok []. Reuse initial and the
   admitted clean edges, derive IRReach and contradict IRSafe.local_.
   Check the translated witness separately. F0020's safety implication
   cannot be inverted. Use Pipeline.replayDead, clean prefix and plain
   safeC_iff_safe, Finite.accepts/.certify with .deadlock, and
   SourceSem.checkReported with Outcome.source_reported. The latter
   requires agreement of source and engine failure priority. Reverse the
   chronological rows exactly once for the translated and F0029 traces.
   No fault, false predicate or missing evaluator result is a deadlock.
6. **Issuance.** Extend Answer, Result, Evidence, row/chunk and kernel
   proofs through Run.verified, compiled quotation and response, receipt
   projection and controls. Update checker schema, installed pins and
   hashes. The Rust evidence API has Mandatory::Deadlock but its violation
   candidate requires a request key. Add a typed mandatory violation,
   binding origin, trace, policy and matched exit in acceptance.rs and
   spock_report. Preserve stopped claims, strict exit 1 for a certified
   violation and distinct unsupported/evidence failures. A successful
   evaluator alone never authorizes a receipt.
