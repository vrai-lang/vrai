# vrai.b0-source/1 statement audit: sign-off packet (working draft)

**WORKING DRAFT, CP4 of 8. Do not sign.** This file collects the independent
audit of the B0 replacement contract so far. It becomes the signature
packet, in the shape of [577-signoff-packet.md](577-signoff-packet.md),
only after the reference statements, the obligation table and the policy
below exist and have been checked mechanically.

- **Target:** `codex/b0` at `cd26ecc94` (tree `d2a69005`).
- **Statements:** the nine in `ci/experimental/f0029/b0-review.json`,
  status `unsigned`.
- **Builds, all from scratch on the audit lane:** a fresh Lean checker
  installation from `cd26ecc94` (`rust_search_stage.py`, 386 shared
  modules), and the `b0-v1-stage` subject for each of the two retained
  packets, `b0_safe` (`d67bf5f4…`) and `b0_bad` (`d95aba9e…`), together with
  `B0V1Reading` and `B0V1Review`.
- **Independence:** no coordination with the b0 lane, and no sealed
  challenge material read. The packets are the b0 lane's retained files,
  selected by the digests in its CP16 reports.
- **Build caveat:** the installation I built has the *reference* source
  pin, `0838ca55…`, with 386 modules. The subject is the author-diagnostic
  `b0-v1-stage` set of the same source files, plus `B0V1Reading` and
  `B0V1Review`. The sealed source installation, with pin `aa257957…` and
  393 modules, is built by `install(source=True)` instead. It compiles
  `B0V1Route` into the library and builds `B0V1Select`, `B0V1Kernel`,
  `RustSearchVerify` and `B0V1Audit` per request. CP5 must rebuild on
  that profile before anything here counts as evidence about the
  installed contract.

## 1. What has been checked so far

| # | Check | Result |
| --- | --- | --- |
| A1 | The nine statement inventories rebuild from my installation. | Both packets give `b0-review.json` sha256 `097803d75dd2776a5b24b352ac1166c0263b861f837da902608f841e5340db13`, which matches the b0 lane, and `b0_v1_review.check` accepts both against the pending policy. This reproduces the b0 lane's tool. It does not replace an independent review. |
| A2 | An independent dependency walk over all nine roots, covering types, values, proofs and the compiled closure (`claude/b0-dep-audit` 2ab81d50e). | 0 forbidden constants, 0 forbidden or import-only imports and 0 legacy copies, for both packets. 12183 constants in 164 modules. Inventories: `b0_safe` `6f7286881ad965fb…`, `b0_bad` `493da5fe22ca1415…`. |
| A3 | The generic statements do not depend on the packet. | Across the two packets, the name-free fingerprints of the seven generic roots are identical. Only `Kernel.checked`, `Kernel.established` and the captured data differ. `attach`, `certify` and `complete` keep their f4cbf11a7 fingerprints. |
| A4 | Trust reached, recounted from the cd26 inventories. | The only axiom referenced directly outside core is `propext`, and `Run.verified` enforces the standard three. There is one opaque, `SpockIR.encodeVal`, and 93 compiled `ctorIdx` `implemented_by`/`unsafe` pairs. Nothing is `extern`. |

## 2. The main gap against the #577 method

The b0 candidate pins, for each statement, the sorted list of declaration
names and owners. As the review doc says, these hashes "do not freeze
definition bodies". Measured against the #577 checks:

| #577 check | B0 candidate today |
| --- | --- |
| M1 reference statement, `Expr.eqv` to the endpoint | none |
| M3 every guarantee leaf an obligation with a body digest | none |
| M4 `⊢ definitions` row hashing the whole statement closure | membership only, no bodies |
| M5 opaque and compiled report on the field-precise form | none on the statement; A4 covers the whole closure |
| M6 and M7 policy admission and minimality | owner lists only, not minimal, with no reason per module |
| prose discharge ledger | none |

Josh cannot sign a body-free membership list as a claim. Section 6 shows
how to close this gap.

## 3. The 140 modules behind `Run.verified`

*Provenance: the owner lists below come from the b0 lane's own statement
walk (`B0V1Review.lean`), rebuilt here. My own statement-level walk does
not exist yet (CP5).*

`Run.verified : CheckedPacket contract capture.1 capture.2`. Through
`Attached`, its statement existentially packs:

- `Machine.Checked`;
- `Derived` (structural production);
- `aligned`;
- `Inputs`;
- `RowEvidence`, the lowering and row validators;
- `project`;
- `Certifies`.

Of its 140 owners, 101 are not reached by `Run.sourceReading`:

| Group | Modules | Examples (declarations) |
| --- | --- | --- |
| Pipeline | 44 | `Pipeline.Lowering.*` (29 modules), `Pipeline.Model` (37), `Pipeline.Layout` (12), `Pipeline.Surface.SeqOps` (4) |
| Model pipeline | 14 | `ModelResolve` (366), `ModelSource` (220), `ModelEvidence` (110) |
| Typed TLA and IR evaluation | 9 | `TypedTLA.Syntax` (325), `SpockIR.Eval` (194) |
| Certificates | 9 | `Cert.NodeCert` (30), `Cert.Spock` (23), `Certificate273.IRClosure` |
| B0 proof side | 11 | `B0Evidence`, `B0Schedule`, `B0Resolve`, `B0Projection`, `B0V1Translation` |
| other | 14 | `Frame`, `Producer`, `Provider`, `FiniteVerdict`, `CertifiedRun.Cover` |

These modules are the structural derivation and lowering evidence. They
are not the source meaning. If Josh signs `Run.verified` as a claim, the
meaning of the old pipeline's lowering becomes part of what he signs.
`Run.sourceReading` reaches 40 modules. None of them is a Pipeline module.
They are the source semantics (`Sem*`), the scope gate (`Scope*`), the
surface checker and syntax, the packet and transport, and the B0 grammar
modules.

## 4. The downstream source statement and ordinary acceptance

`Run.sourceReading` states the following for the captured packet:

- `continuationFree` holds of the program;
- some receipt `s` is the projection of the packet's rows;
- `Certifies "vrai.b0-source/1"` holds of the packet's graph, call,
  sites and summary;
- `Outcome.Agrees` holds;
- `Safe g model` holds for a closure, and `¬ Safe g model` for a named
  invariant failure.

`Certifies` carries these fields:

- `version`;
- `checker`, which is ordinary acceptance;
- `selected`, meaning B0 grammar and budget, plus `Layout`;
- `bound`;
- `engine` (engine-linked mode);
- `accepted`, the Boolean scope gate;
- `verdict`.

A closure verdict includes `Closure` and `FiniteClaim`, which in turn
carries:

- `inCheckerDomain`;
- `InScope`;
- no source witness;
- `Safe`.

`Safe` is the reachability invariant of the source semantics
(`SemSystem.lean:302`).

**The violation side has not been read yet.** `Safe` is `False` whenever
`load` is not `.ready`, so `¬ Safe` alone says little. Whether
`FiniteViolation`, `Replay` and `EngineNames` pin a successful load and a
real reachable failure is the first thing to check in CP5. If that content
lives only in `verdict`, Josh has to decide on it.

**Ordinary acceptance** is in better shape than #577's T5. For the
captured packet it is proved, not assumed: `Kernel.checked` evaluates
`checkModel` with `cbv`, and `Run.verified` discharges `ordinary` through
it. The generic theorems (`attach`, `checkedPacket`, `complete`) keep
`ordinary` as a premise. What remains assumed is custody: that
`capture.1.graph` is the user's source. That rests on the exporter, on
hashing, and on the `kernel_rfl` equality between the spliced capture and
`proposedPacket`.

## 5. Choices Josh must make explicitly (draft)

1. **Which statement is the claim.** Either `Run.sourceReading` (40
   modules, source semantics only) with `Run.verified`'s `Attached`
   witnesses classified as proof side, or `Run.verified` including the
   101 lowering and pipeline modules.
2. **Deadlock excluded.** `Layout` pins `deadlock.enabled = false`, so a
   B0 closure says nothing about deadlock.
3. **Bounded scope.** The claim is limited to `limits = ⟨127⟩`, the B0
   grammar (`SpecB0`, `Within installed`) and `continuationFree`
   programs (#608).
4. **Invariants only.** `Layout` requires generated slots and
   assumptions to be empty, so a claim covers request invariants alone.
5. **`Certifies.unique`.** Decide whether uniqueness of the receipt's
   reading is part of the claim or a sanity theorem.
6. **Owner pins of realized declarations.** Lean attributes a realized
   match equation or splitter to whichever imported module realized it
   first. Between the 07ae57dfc and f4cbf11a7 builds, four
   `Pipeline.ands.match_1` splitters moved from `Pipeline.Lowering.Sim` to
   `Pipeline.Surface.Tr.Base`, with no change in meaning. Name and owner
   pins can therefore drift, or report a legacy owner, without any change
   in meaning. Body pins are needed.
7. **The opaque `SpockIR.encodeVal`.** It is reached from the closure.
   Decide whether its meaning is needed and trusted.

## 6. Remaining plan (CP5 to CP8)

- **CP5.** Reference statements for the nine endpoints, written apart from
  the source, plus a `b0` external case for the #577 tool on this branch:
  `Expr.eqv`, leaf obligations, `⊢ definitions`, and a field-precise
  opaque search.
- **CP6.** A B0 policy listing the admitted modules with a reason each,
  covering the 40 reading modules and whatever the decision in 5.1
  admits, run through the minimality mutants.
- **CP7.** A ledger of prose discharges for the premises. The strict run
  happens on both packets and its controls must be red before the fix.
- **CP8.** The signature packet in the #577 shape. The Ops host command
  goes in the handoff.
