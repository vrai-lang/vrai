# #557 private proof contract and unsigned #577 proposal

Review requested for `vrai.proof-source/1` at the two fixture inputs below.
This is an isolated experiment. No signature, installation, driver selection,
public claim, or change to the search protocol is implied.

## Statements proposed for review

[ProofStatement](ProofStatement.lean) imports only `SemSystem`. The two closed
roots in [ProofVerify](ProofVerify.lean) are in namespace `ProofSource.Run`.

```lean
verified : Certifies original target capture
sourceReading : Admitted original target capture ∧ SourceSem.Safe original target
```

`original` and `target` are quoted independently from the original graph
export and requested model. `capture` is the second read of a proposed packet.
Neither theorem has a hypothesis. `Certifies` requires both admission and
source safety. The signature would cover these statements, the two literal
input and capture pairs, their definitions and the policy below. The
allowlist checks module reachability. It cannot detect a changed definition
within an allowed module, so reviewers must also pin the reviewed revision
and inspect statement changes before signing.

Admission checks the exact version, decoded graph equality, model equality
and a total match against a successful source load. The binding records

* the state owner, declaration order and every post-deduplication start in
  load order, with 1–32 complete integer records,
* assumption and invariant occurrences in order, including model entry
  position, list index, written path and written and declaration spans,
* direct range fields with position, name, span and inclusive endpoints,
  with one shared physical slot before the ordered request slots, and
* the effective deadlock bit and explicit entry and span when present.

Only plain integer fields and direct literal ranges are in scope. The
source load remains authoritative. The cap applies after loading. The
tuple prover can refuse additional shapes or fail to establish induction.
The guarantee concerns the decoded Surface graph. The parser, AST exporter,
local file handling, stock Lean installation and gate runner are trusted
infrastructure. There is no theorem about source text parsing, Rust lowering,
finite closure, temporal properties or the installed checker.

## Gate and policy

Run the [proof-contract recipe](../justfile) with a fresh absolute output
directory under `/private/tmp`, lane guard, Lean 4.37.0 and AST dumper.
It rebuilds the prior pilots. [gate.py](gate.py) uses a fresh directory per
case and compiles the following stages in separate processes.

1. [ProofQuote](ProofQuote.lean) proposes a canonical packet. The wire
   graph is the original JSON export as a string. The packet has only
   `tag`, `graph`, `model` and `binding`. Re-encoding must match exactly.
2. [ProofAdmission](ProofAdmission.lean) checks the first read by kernel
   equality. [ProofKernel](ProofKernel.lean) proves safety from the
   original graph with `prove_tuple`. No search or supplied strengthening
   contributes to either successful proof.
3. [ProofCapture](ProofCapture.lean) reads the packet again. `verified`
   proves equality of the entire second decoded packet with the first and
   transports the established theorem. `sourceReading` projects both facts.
4. A separate [observer](ProofAudit.lean) requires both compiled roots.
   [ProofPolicy](ProofPolicy.lean) starts at each theorem type and follows
   referenced definitions transitively. It requires exact equality with the
   [80-module list](statement.modules) compiled into the policy. The 70
   individually named Init modules have no wildcard exemption. The ten
   project modules are `Surface.Syntax`, `ScopeIdentity`, `SemObservation`,
   `SemValue`, `SemFrame`, `SemEval`, `SemSystem`, `ProofStatement`,
   `ProofInput` and `ProofCapture`. A separate full proof and import audit
   uses the unmodified [B0 inventory observer](../../f0029/B0V1Inventory.lean).
   It forbids both `Pipeline.Surface.Tr` and `Pipeline.Surface.Verify`
   prefixes. Axioms are limited to `propext`, `Classical.choice` and
   `Quot.sound`.
5. Only after successful process exits, the audit marker and the transport
   identity checks does Python rename a temporary response to
   `verified.json`. No Lean module writes a receipt. The private response
   contains the audited packet, theorem name and safe status. It has no
   search rows, closure, counters or trace. The runner checks receipt
   presence for each fixture, including all negative outcomes.

The intended future consumer is the certification driver's source safety
route. Independent review and a human #577 decision are pending. Activation
would separately require checked transport from the invocation, signed
dependency pins, selection and resource policy, and failure handling.

## Review evidence

Cold run based on `6a4c9cbe6` with memory pressure level 1. The prerequisite
build passed 53 modules and 96 axiom checks. Each fixture incurred a separate
kernel compilation and second-read verification. Times are Lean theorem
timings, excluding process startup, quotation and policy checks.

| Fixture | Kernel proof | Second read theorem | verified constants | sourceReading constants | Imports per root |
| --- | ---: | ---: | ---: | ---: | ---: |
| two_phase_handshake::mc | 1,419 ms | 2 ms | 4,180 | 4,183 | 1,119 |
| hour_clock::hc | 976 ms | 2 ms | 4,179 | 4,182 | 1,119 |

Each statement closure contained 3,766 constants for `verified` and 3,764
for `sourceReading`. All four full audits found zero banned constants and
zero banned imports. All four roots used exactly the three permitted axioms.
Both packets specify default enabled deadlock checking. The handshake
has one start and request slot 0 for `State::inv`. The clock has all 12
starts and only generated slot 0 for `hr` in 1 through 12.

Under the recipe output, inspect `contract/{clock,handshake}/` for
`packet.json`, `verified.json`, `ProofAudit.log`, and each root's
`.modules`, `-constants.json` and `-imports.json` inventories.
The following SHA-256 values identify the proposed review inputs.

| Artifact | SHA-256 |
| --- | --- |
| statement.modules | `995be470da3b093acc4939e6ee76e8b60be05a6197336dc8c2416e036bf8797b` |
| clock/packet.json | `86af0935dfc16b99fbba07955d14b293540b25cab47a6c75ad433cc585e8e8d0` |
| handshake/packet.json | `8e8127ad660d41adb414eb8994d40d9939c138b1dcf425a2ab3f7a3bc8a3b9c8` |

All 16 controls left `verified.json` absent. The 15 rejections cover
crossed packets, isolated graph/model/version changes, a dropped start,
a dropped slot, changed range, reordered predicates, changed deadlock bit,
an extra search field, a packet swap between reads, a proof-side premise,
an unauthorized alias, an empty root list and a premature headline.
The last four exercise the actual observer with scratch-only module changes.

The remaining control, [weak](weak.spock), produced `unresolved`.
[ProofWeak](ProofWeak.lean) separately checked that the interval admits 1
and the step to 3 breaks preservation. This supplies no reachability or
violation evidence. The fixture runner recognizes the specific arithmetic
proof failure and stops on unexpected diagnostics. It is not a general
failure classifier.
