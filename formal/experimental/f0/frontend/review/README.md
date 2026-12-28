# Unsigned language profile v1.0.1, Wave 5 CP4

Proposed D1 and #577 review material for the experimental source checker.
No approved statement, installed issuer, active headline or signature.
The review unit is one semantic revision across models. Proof production,
checking and source custody still apply to each job. Any change to these
pins requires a fresh comparison and human review, including changes to the
canonical evaluator. No B0 approval transfers.

## What v1.0.1 changes

Do not sign the v1.0 pins. Under them the kernel accepted `Safe` for models
in which the engine finds a violation, because a bare constructor shared by
two types could resolve to the wrong one. The reader now refuses these
models. See [shared names](../canonical/README.md#shared-names-v101).

* Two source pins changed, [Canonical.lean](../canonical/Canonical.lean) and
  [ModuleWalk.lean](../modules/ModuleWalk.lean). The D1 inventory hash and
  the constant counts follow from them.
* The seven printed statements, their imports and the axioms did not change.
  Neither did D1's root row for `SourceDraft.Claim`, although `Claim` now
  admits fewer sources. Read the source pins, not only the root rows.
* The 47 ledger outcomes hold. The ledger's constant and import counts, and
  the `cohort` evidence, come from v1.0 and were not regenerated.

### Names that Spock reads itself

A later change to the reader moved the same pins again. In an imported file
that declares a constructor `Some` or `None`, a type named like a built-in
one, or a function such as `maps`, the linker read the built-in name as the
declaration. It now keeps the built-in names as
[prelude names](../modules/README.md#names-that-spock-reads-itself) says.

* One source pin changed, [ModuleWalk.lean](../modules/ModuleWalk.lean). The
  D1 inventory hash and the constant counts follow from it.
* The seven printed statements, their imports and the axioms did not change.
* `packet.py` reproduced the earlier pins byte for byte from the earlier
  reader, against the reference tree of `43f931c65f`. The compiled reference
  of a later tree gives another `legacy` hash and inventory hash.

### Imported names

A bare name that an import renames now means the declared name, as
[imported names](../modules/README.md#imported-names) says. Before, the linker
looked for a constructor with the written name. It could find another one, or
none, and then a pattern took every value. A local that is not a function no
longer hides the function of that name from a call. An alias in front of a
constructor no longer leads to a function of the same name.

* Three source pins changed, [ModuleScope.lean](../modules/ModuleScope.lean),
  [ModuleWalk.lean](../modules/ModuleWalk.lean) and
  [ModuleResolve.lean](../modules/ModuleResolve.lean). The D1 inventory hash
  and the constant counts follow from them.
* The seven printed statements, their imports and the axioms did not change.

### A bare `Self`

Outside an `impl`, the linker read a `Self` that stands alone as a declared
`type Self`. Spock refuses it there, and now the linker does too.

* One source pin changed, [ModuleWalk.lean](../modules/ModuleWalk.lean). The
  D1 inventory hash follows from it.
* The seven printed statements, their imports and the axioms did not change.

### Names that an import gives to something else

From the review of #1633, the linker now refuses an imported `Self` in a type,
a call of an imported function that a local of unknown type may hide, and a
built-in type name in an imported file if the entry has an atom type of that
name.

* Three source pins changed, [ModuleScope.lean](../modules/ModuleScope.lean),
  [ModuleWalk.lean](../modules/ModuleWalk.lean) and
  [ModuleResolve.lean](../modules/ModuleResolve.lean).
* Three project constants are new, so `const` is 2,137. The D1 inventory hash
  and the count of each root follow.
* The seven printed statements, their imports and the axioms did not change.

## Statement to read

Start at [SourceStatement.lean](../contract-design/SourceStatement.lean),
then inspect [Canonical.lean](../canonical/Canonical.lean) and the 29 project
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

## Wave 5 evidence

The [cohort ledger](outcomes.tsv) covers 47 graph/model pairs from
[P1's unified census](../census/unified/unified.tsv) at
`5e0029a0652f2b384cd84100bc3ab0bafc4a2e01`. The final columns give the
constant/import counts of each application. All 23 symbolic proofs overlap
finite closures. Repeated proofs contribute one outcome per pair.

| Scope | Safe | Violation |
|---|---:|---:|
| Full | 10 | 2 |
| Projected | 32 | 3 |

`increment_racy`, `pcr_stages` and `peterson` still have pending refinements.
Their application terms retain the complete canonical request lists.
The coverage equations bind the positions, targets and methods. Other
applications use literal empty lists. The graph hashes, canonical scope,
state counts and final diagnoses are compared with the census. A failure
slot comes from the replayed witness, never the model's expectation.

The statement uses `Context.Safe` and `Context.Violation`. Read
`Context.transition`, `edges`, `Reached`, `path`, and `diagnostic` together
with [CanonicalEval](../semantics/CanonicalEval.lean). A completed original
source step is preserved. Only selected construct gaps retry with the
expanded evaluator. Diagnosis can retry construct gaps. A remaining gap
cannot witness a clean state or a final failure. Symbolic proofs enter via
[CanonicalInduction](../census/induction/CanonicalInduction.lean) and
`preserveSafe`. No change to the generic tuple adapter is required.

This ledger is regression evidence, outside the review unit. There are
zero model-specific signatures. Adding another application of an unchanged
profile does not add a statement to its allowlist.

## Review procedure

Use `just packet OUT D1 RUNNER LEGACY` in this directory with absolute paths,
fresh OUT, stock Lean 4.37.0, the external `formal/experimental/b0dep` from
`e14e88923b94dff1ab4bf464eb9a17b2a9f986c4`, a D1-compatible Lean runner
(`--lean-path` and final JSON process status on stderr), and the compiled
reference tree containing all 707 modules in its `b0-legacy.list`.
Run `just controls OUT D1` after success. The independent application
fixtures use [measure and projection](../contract-design/README.md).
After measurement, use `just restrictions MEASURE` here with that measurement
directory. Use `just cohort JOBS OUT P1` with a fresh JOBS and a trusted
P1 evidence directory containing SHA256SUMS and the finite and induction
builds. The recipe recompiles each Replay and applicable Proof module
against OUT/lib and P1's supporting libraries. It checks the shared claim
in Apply and walks each proof with P1's auditBound in ApplicationAudit.
Treat the retained supporting objects, generator inputs and manifests as
trusted local build inputs. Never run this recipe on untrusted Lean code.
The local recipes do not install anything.

| CP4 scenario | Expected behavior | Evidence |
|---|---|---|
| S1 | Full closure for one process, exact failure trace for two | `measure`, lost_update |
| S2 | Projected induction, reject Full and shifted setting | `projection`, fair_recovery |
| S3 | Reject filters, bad binding and dirty replay | `restrictions` on both graphs, `Refusals`, `refuse_constraints` |
| S4 | Detect policy and dependency corruption | `packet`, `controls` |
| S5 | 47 distinct claims, including the three pending lists and 23 overlaps | `cohort` |
| S6 | Kernel reduces ordered omissions with multiple settings and repeated refinement positions | `Refusals`, cases 20 and 220 |

1. Compare [pins.json](pins.json) with OUT/proposal.json, including SHA-256
   for the compiled inputs' source files, audit sources, external tools,
   frozen inventories, statement printout and complete D1 inventory.
   The recipe generates an **unsigned candidate** in OUT only. A mismatch
   fails. The tracked pins are proposed review inputs with no authority.
2. Read [statements.tsv](statements.tsv) and the [project import closures](imports.json)
   alongside the actual definitions. D1 prints the
   type of a definition, so the type hash alone cannot freeze its body.
   Check OUT/d1/inventory.txt for root fingerprints, transitive imports by
   root, kernel and compiled dependencies, exemptions and trust records.
   See OUT/d1/run/{report,legacy}.txt for raw evidence. The candidate has 2,104 kernel
   and 33 compiled-only project constants, 4,961 root/import pairs, 903
   generated exemptions, 33 implemented-by and 33 compiled unsafe entries.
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
   Controls remove Canonical and CanonicalEval separately, add a proof
   module, insert a premise into the statement report and corrupt inventory,
   reference, configuration and module-list copies.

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
claimed. Human review of this exact revision remains pending.
