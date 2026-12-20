# Two-author challenge evidence

This note covers the scorer at the accepted driver revision `51f760bf4`.
The [preregistration](Preregistration.md) specifies the grammar, custody
and the checks required beyond the scorer.

## Reading the two results

The scorer checks the captured command, source, stdout and stderr against
the capture seal. It uses `blind_evidence.observe` to reconstruct the request
and receipt from the retained bytes and pinned installation. This checks
the binding of the installed verifier result. It does not run Lean again.
It writes a separate result for each source before judging the pair.

**Custody is part of the protocol.** The coordinator must retain the
first-run capture SHA-256 from the live trial output independently of the
bundle, before scoring or transferring files. Use that value at scoring.
Replacing the bundle and recomputing both the receipt and the outer seal
can pass offline consistency checks if the scorer accepts a replacement
digest. A missing independent record or a mismatch prevents acceptance.
See the [preregistration](Preregistration.md).

| Checked evidence | Invariant preservation | Fault freedom | Deadlock freedom | Production correspondence |
|---|---|---|---|---|
| Production family with both requests and deadlock on | established | established | established | established |
| Structural family with those requests | established structurally | established structurally | established structurally | unassessed |
| Inconclusive combined proof with those requests | open | open | open | unassessed |
| Replayed user invariant violation | refuted | unassessed | unassessed | unassessed |
| Replayed step or predicate fault | unassessed | refuted | unassessed | unassessed |
| Replayed deadlock | unassessed | unassessed | refuted | unassessed |
| Unsupported, evidence failure or rejected realization | unassessed | unassessed | unassessed | unassessed |

The JSON field `dimensions` uses four values. The report's domain and backing
qualify them. Invariants refer to user requests on reachable states. An
unchecked dimension stays unassessed, even on an otherwise clean trace.
Only a reached failure refutes a safety dimension. A mutant replay concerns
that source at its anchor only. It never changes the safe source's verdict.

The family artifact requests `F0029.Bridge.Generated.everyPositive`.
The last phase must be `DriverUniversal` with production backing.
`driver.py` sets that backing only after `realize` reads the exact family
and `F0029.Bridge.Generated.originalVerdict` statements' names from the
audit witness. `installed/ProductionAudit.lean` checks both statements
against independent references. The scorer records the pair as
`verifier_endpoints` on that basis. The stdout artifact alone names only
the family endpoint.

The custodian compares the mutant's recorded predicate name, occurrence,
slot and reached trace with the sealed prediction. Mechanical pair acceptance
alone cannot establish authorship, minimality, novelty or the distinguishing
protocol requirements.

## Export identity and #597

The scope here is a single well-typed model in one file with no imports,
traits, interfaces, effects or handlers. This applies to the mutant too.
In `spock_types/src/effects/mod.rs`, `resolve_lifted` returns
`Resolved::none` for the empty interface set before `effects.check_file`.
The unordered choice in `effects/walk.rs` (`whole`) is unreachable.

The CLI invokes `surface_ast_dump` in capture mode without optional flags.
The export contains the relative entry, root `.`, one parser tree in source
order, a single model name and its successful lowering value `null`. There
are no imported files, trait expansions or additional models whose lowering
diagnostics could enter the export. The scorer checks the one-file,
one-successful-model boundary on every reconstructed packet. This matters
because `certified_strict/proof/bundle.rs` checks only the selected model's
lowering. An unrelated failing model could otherwise change the full export.

| Value | What it binds and when it varies |
|---|---|
| Graph | `certified_strict.rs` hashes relative entry, ordered file contents and sorted resolution edges. Edges are empty here. No diagnostic or invocation ID enters this digest. |
| Settings | `certified_strict/proof.rs` includes the exported surface and serialized program, including absolute source path, plus policy, requests and limits. Keep the source path fixed. The CLI rechecks graph, program and bundle during certification. |
| Receipt | The verified request and artifact include the identity with a fresh invocation nonce. Independent calls should have different receipts. Compare the retained packet with its own digest. |

`scorer-test` compared eight fresh exporter processes per development
family against both retained production packets. All eight stdout byte
strings per family matched and all edge lists were empty. Cold and warm
graph and settings digests agreed within each family. Invocation IDs and
receipts differed. No source of unordered export data was found within
this scope. These are source inspection and binary observations, with no
claim about malformed files, multi-model inputs or the effects fixtures.
