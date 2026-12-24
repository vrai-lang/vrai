# #557 unified proof gate and revised #577 proposal

**Unsigned.** Josh's review is requested for the two closed statements below
at the four pinned inputs in this revision. The proposed tag is
`vrai.proof-source/2` because typed starts change the packet format.
The [original /1 proposal](../contract/README.md) at `7e04d16b9` remains
unchanged and separately runnable. Neither tag is installed.

## Proposed scope

[ProofStatement](ProofStatement.lean) imports only `SemSystem`. The
[verification module](../contract/ProofVerify.lean) defines the same two
roots in namespace `ProofSource.Run` for every fixture.

```lean
verified : Certifies original target capture
sourceReading : Admitted original target capture ∧ SourceSem.Safe original target
```

`original` and `target` come from the original export and requested model,
independently of the proposed packet. `capture` is the second packet read.
`Certifies` requires both admission and source safety. Admission checks the
tag, entire decoded graph and model by equality. It recomputes the binding
from a successful source load, including the following data.

* Owner, ordered unique field names, corresponding field layouts, and
  all 1–32 complete post-deduplication starts in load order.
* Named atom domains with 1–32 distinct labels in ordinal order. Each atom
  start carries its domain and an in-range ordinal.
* Total atom-keyed maps with a named variant and 1–32 distinct, nullary
  constructors in declaration order, including names and declaration spans.
  The source key vector must equal the complete canonical domain vector.
  Each start supplies exactly one tagged map with ordered key and constructor
  ordinals per map field. A missing value cannot disappear through a zip.
* Integer and direct literal range layouts, generated occurrences and
  inclusive endpoints. Generated checks share a physical slot before
  ordered requested predicates. Assumption and predicate occurrences retain
  entry, index, path and both source spans. The effective deadlock bit and
  any explicit entry and span are bound.

The proposed review covers these definitions and the four input and
packet pairs below at the reviewed commit. Module membership alone cannot
pin definitions within a module. The source theorem concerns the decoded
graph. The parser, exporter, local file handling, runner and Lean toolchain
remain trusted infrastructure. There is no search completeness, temporal
or driver guarantee.

## Shared gate

Run the [proof-contract-v2 recipe](../justfile) with a fresh absolute
directory under `/private/tmp`, the lane guard, stock Lean 4.37.0 and AST
dumper. The [runner](gate.py) uses a fresh directory per case. It uses
only three revised Lean modules, [ProofStatement](ProofStatement.lean),
[ProofQuote](ProofQuote.lean) and [ProofKernel](ProofKernel.lean).
The remaining Lean modules and policy are shared with /1.

1. Quote the original graph and model. Accept only the canonical wire
   encoding with exactly `tag`, `graph`, `model` and `binding`. Check
   [admission](../contract/ProofAdmission.lean) on the first read.
2. Prove source safety by `prove_tuple` on the original input. Map and
   scalar induction machinery stays on the proof side.
3. Reopen the packet in a separate Lean process. Prove equality of the
   entire second decoded packet to the first and transport the certificate.
4. Require both roots, no headline, exact statement closures by module,
   the axiom policy and full dependency inventories. The
   [policy](../contract/ProofPolicy.lean) uses the unchanged
   [B0 observer](../../f0029/B0V1Inventory.lean).
5. Require the successful audit marker and byte equality of both Lean read
   snapshots, the runner's original proposal and the final packet. Recheck
   graph, model and tag. Only then atomically publish `verified.json`
   containing the packet, theorem name and safe status. There are no search
   rows, counters, closure or traces.

The exact [80-module allowlist](../contract/statement.modules) is unchanged.
Its SHA-256 is `995be470da3b093acc4939e6ee76e8b60be05a6197336dc8c2416e036bf8797b`.
It consists of 70 pinned Init modules and `Surface.Syntax`, `ScopeIdentity`,
`SemObservation`, `SemValue`, `SemFrame`, `SemEval`, `SemSystem`,
`ProofStatement`, `ProofInput` and `ProofCapture`. No tuple engine,
quotation code or issuing proof module is allowed in the statement closure.

## Evidence for review

Cold run based on `13b378d8f` at memory pressure level 1. All 62 prerequisite
modules and 127 axiom checks passed. Times measure theorem elaboration
excluding process startup, quotation and audits.

| Source model | Starts | Slot 0 | Deadlock | Kernel | Second read theorem | verified constants | sourceReading constants |
| --- | ---: | --- | --- | ---: | ---: | ---: | ---: |
| two_phase_handshake::mc | 1 | inv | enabled | 1,880 ms | 2 ms | 4,298 | 4,301 |
| hour_clock::hc | 12 | generated | enabled | 1,623 ms | 2 ms | 4,314 | 4,317 |
| asynch_interface::three_data | 6 | generated | enabled | 2,357 ms | 2 ms | 4,296 | 4,299 |
| tcommit::three_rms | 1 | consistent | disabled | 2,328 ms | 2 ms | 4,251 | 4,254 |

For each input the statement closures contain 3,808 and 3,806 constants
respectively. Each of the eight full audits has 1,123 imports, zero
legacy constants and zero legacy imports under `Pipeline.Surface.Tr` and
`Pipeline.Surface.Verify`. Each root uses exactly `propext`,
`Classical.choice` and `Quot.sound`.

Source and exported graph hashes match [files.tsv](../census/files.tsv).
Under the recipe output, each `contract-v2/<case>/` directory contains
the packet, both read snapshots, receipt, `ProofAudit.log`, and per-root
`.modules`, `-constants.json` and `-imports.json` inventories for a success.

| Case | packet.json SHA-256 |
| --- | --- |
| handshake | `076a3fbc7583c2bfb7171f8a5c5a815425546ef8a9a85ab5980c5f823a2b9cf8` |
| clock | `3358d2e3ef30a5c2c70520fbd3d57f0aa4573dd0e946d1889bbc00c5bf492d55` |
| interface | `0860545c2a3bcf392ccd8b9e8700bd90bd6d39fe31ba27c5ede1c2b25c55d00c` |
| tcommit | `6f8aef31cd86adc9bae1732993fa0b7aa3d53010e6d60690a249fa10cd9647b6` |

## Failure controls

All 26 controls left both `verified.json` and `result.tmp` absent.

* 20 failed admission. Crossed packets, graph, model, tag, search field,
  omitted starts, slot and range edits, predicate order and deadlock
  edits exercise the original checks. Additional cases cross atom and
  map domains, reverse domain labels or start order, omit an atom start,
  reorder constructors, omit or reorder keys, corrupt a valid ordinal
  and change the stored variant. The search field fails canonical decoding.
  The other edits reach the kernel equality check.
* Substituting the transaction packet for the interface packet between
  reads fails `ProofVerify`.
* Four scratch module mutations fail `ProofAudit`. They introduce a
  proof-side premise, an unauthorized alias, an empty root list or a
  premature headline.
* The [weak fixture](../contract/weak.spock) alone returns `unresolved`.
  [ProofWeak](../contract/ProofWeak.lean) checks that the candidate admits
  1 and the step to 3 breaks preservation. That is insufficient evidence
  for a reachable violation. The runner requires the expected arithmetic
  failure for this specific control and stops on unexpected diagnostics.

The future consumer is the certification driver's source safety route.
Independent review and a human signature decision precede any integration.
Driver selection, installation, signed inventory changes and public claims
remain outside this experiment.
