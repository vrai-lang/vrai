# Unsigned language profile, Wave 5 CP2

Proposed D1 and #577 review material for the experimental source checker.
No approved statement, installed issuer, active headline or signature.
The review unit is one semantic revision across models. Proof production,
checking and source custody still apply to each job. Any change to these
pins requires a fresh comparison and human review, including P1's next
reader. No B0 approval transfers.

## Statement to read

Start at [SourceStatement.lean](../contract-design/SourceStatement.lean),
then inspect [Canonical.lean](../canonical/Canonical.lean) and the 26 project
modules in [statement.modules](statement.modules). The proposed exact
application is

```lean
SourceDraft.Claim graph model scope [] pending outcome
```

* The decoded graph and model must yield one successful `F0.Canonical.read`.
  Its source, ordered exclusions and complete pending list must agree.
  Refinement requests keep their individual targets and mappings. The
  omitted setting appears once per canonical position. Full requires no
  projection or pending requests. Projected requires a nonempty ordered
  omission list. Neither proves deferred refinement, fairness, temporal
  or step properties. Even Full names the admitted state checks only.
* Starts must be nonempty and the resolved assumptions must succeed.
  Safety means every reachable state has a clean diagnosis under that
  context, including its deadlock policy. Violation binds a nonempty
  final-first trace, all legal steps, clean earlier diagnoses and the
  exact final failure. There is no shortest-trace guarantee.
* A nonempty constraint slot is impossible by `refuse_constraints`.
  The loader must also reject constrained input. The reserved `SafeC`
  design is outside the claim closure. Enabling it requires new review.
  Refusal, budget exhaustion, gaps and expected outcomes supply no proof.

[SourceFamily.lean](../contract-design/SourceFamily.lean) gives the generic
`byInduction`, `byClosure` and `byViolation` lemmas. Their premises belong to
proof construction. Only the six-argument conclusion is proposed for jobs.
`recover_full` extracts full canonical safety when no setting was omitted.
`SourceAdapters` and model witnesses are benchmark inputs outside this packet.

## Review procedure

Use `just packet OUT D1 RUNNER LEGACY` in this directory with absolute paths,
fresh OUT, stock Lean 4.37.0, the external `formal/experimental/b0dep` from
`e14e88923b94dff1ab4bf464eb9a17b2a9f986c4`, a D1-compatible Lean runner
(`--lean-path` and final JSON process status on stderr), and the compiled
reference tree containing all 707 modules in its `b0-legacy.list`.
Run `just controls OUT D1` after success. The independent application
fixtures use [measure and projection](../contract-design/README.md).
After measurement, use `just restrictions MEASURE` here with that measurement
directory. The local recipes do not install anything.

| CP2 scenario | Expected behavior | Evidence |
|---|---|---|
| S1 | Full closure for one process, exact failure trace for two | `measure`, lost_update |
| S2 | Projected induction, reject Full and shifted setting | `projection`, fair_recovery |
| S3 | Reject filters, bad binding and dirty replay | `restrictions` on both graphs, `Refusals`, `refuse_constraints` |
| S4 | Detect policy and dependency corruption | `packet`, `controls` |

1. Compare [pins.json](pins.json) with OUT/proposal.json, including SHA-256
   for the compiled inputs' source files, audit sources, external tools,
   frozen inventories, statement printout and complete D1 inventory.
   The recipe generates an **unsigned candidate** in OUT only. A mismatch
   fails. The tracked pins are proposed review inputs with no authority.
2. Read OUT/statements.tsv alongside the actual definitions. D1 prints the
   type of a definition, so the type hash alone cannot freeze its body.
   Check OUT/d1/inventory.txt for root fingerprints, transitive imports by
   root, kernel and compiled dependencies, exemptions and trust records.
   See OUT/d1/run/{report,legacy}.txt for raw evidence. CP2 has 1,964 kernel
   and 32 compiled-only project constants, 4,940 root/import pairs, 820
   generated exemptions, 32 implemented-by and 32 compiled unsafe entries.
   No shared-copy exceptions. D1 checks raw and alias fingerprints against
   the reference. Name-free 64-bit hashes are a copy detector with collision
   and rewrite limits, never a semantic equivalence proof.
3. Inspect OUT/Inspect.log and roots.json. The independent Lean walk includes
   core dependencies, checks the statement's owners and transitive imports
   against the allowlist, and checks all seven roots for legacy and search
   dependencies. Only propext, Classical.choice and Quot.sound are permitted.
   D1 separately records project axioms and trusts the core distribution.
4. Inspect [Refusals.lean](Refusals.lean) for metadata, feasibility, prefix
   and diagnosis controls. [Inspect.lean](Inspect.lean) tests the application
   shape, a proof-side premise, an empty review queue and a premature
   headline. This queue is distinct from model refinement requests.
   Controls also remove a required module, add a proof module and corrupt
   inventory, reference, configuration and module-list copies.

## Open trust and activation boundaries

Trust the Lean kernel and distribution, build host, external runner,
audit code, reference object provenance and custody of the reviewed pins.
The theorem begins at a decoded graph. Parser, file resolution, graph
quotation, source-byte binding, and correspondence to installed engine
behavior need separate evidence. Search may propose a witness only.

The policy inspects the generic family and adapter conclusions. It does
not authenticate a concrete endpoint. A future #520 consumer must check
a closed, premise-free application against independently bound graph,
model, scope, requests and literal outcome, audit argument dependencies
as well as the family, and reject any unauthorized projection or policy
drift before issuing anything. No #577 sign-off or #520 integration is
claimed. Stop here for CP4 semantic integration and renewed audit.
