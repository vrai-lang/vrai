# Installed whole-family challenge (#576)

Start from #587 at `f1313cc98`. The experimental installed consumer is
`spock check` with automatic certification and the positive carrier
domain. Keep the input source, model name and carrier as the only proof
inputs. The [model evidence gate](f0029-model-evidence.md) proved
preservation even for unsafe models. Its independently written variations
did not exercise induction.

## Checkpoints 1–2 · Dependency inventory

Paths below are relative to [the experimental directory](../../formal/experimental/f0029/).

| Boundary | Existing reusable work | Information still needed |
| --- | --- | --- |
| Installed request | Rust `Strategy::choose` in `certified_strict/proof.rs` selects parametric on a family request with no witness. `DriverSelect` uses the exported graph and original selection. | The user names the carrier. `DriverProbe` checks the numbered labels, freshness, single domain, exact request keys and generator applicability. No additional inductive list is admitted here. |
| Resizing | `ParametricInput` proves plan stability, selection, size, original graph recovery and exact occurrences. | The kernel must reduce the concrete plan with symbolic fresh labels. Receipts require no assumptions or parameter assignments. |
| Emission | `FamilyActionEvidence` and the #587 start, predicate and model templates give `evidenceModel` and `evidenceModelAnchor`. | These leaves are absent from the installed proof phases at the base. Their model identity, full outcome and safety equivalences still need to be joined to induction on the **same** checked instance. |
| Induction | `RecordGenerator` reflects checks, uniform initialization and guarded returns. `RecordBase` and `RecordStep` discharge the equations and preservation conditions. `Induction.conclude` proves load readiness and safety. | The author supplies all strengthening as ordinary invariant requests. The conjunction must hold initially and survive every enabled return on every represented satisfying state. A successful progress proof uses a global branch or actor zero. The single-map generator has separate restrictions and requires deadlock checking off. |
| Installed conclusion | `DriverUniversal` currently audits `agreedEverySize`, the anchor and request agreement. Rust checks a fixed five-phase sequence. | Require the generated safety proof in the universal result before reporting a claim. Keep the phase and receipt contracts, guard against recording imports in the structural stage and account for all installed templates in the freeze. |
| Production | `FamilyReaders` supplies production selection and ordered requests. `FamilySafetyTransfer.frontend_safe` already transports source safety. | The existing `acceptedFull` and `familyAgreement` depend on family-specific checker derivations, translation and evaluation facts. The generated model is the structural model. Selection alone cannot identify the production meaning. |

In the notation of `FamilyElabSafe`, the missing general theorem for each
supported input has this conclusion, with only `n` and positivity supplied
after generation.

```lean
∀ (n : Nat) (pos : 0 < n), ∃ r : Pipeline.Surface.Meaning,
  (Pipeline.Surface.Tr.Frontend.tr (graphAt n)).meaning request.2 = .ok r ∧
  Family.OutcomesAgree r.model (instanceAtSize n pos).source
```

This includes successful production checking and translation, plainness,
assumptions, ordered initialization and successor outcomes including faults,
all invariant readings and deadlock policy. Existing G4 derivations prove
the two conjuncts for particular families. No attempt here will reconstruct
recording tables from the structural evidence. Report structural success
separately and leave production certification open until this connection
is established. Specialization independence under #551 remains separate.

## Trial boundary

At checkpoint 4 freeze the [independent author sheet](f0029-whole-family-author.md)
at `6f9660564`, SHA-256
`df6aa31b329e4a994baeb0b9b3e1f65a00cc3f80701a35f1c164eac6ba5d262e`.
Only that sheet goes to the author. The coordinator keeps the selection,
carrier, original files and scoring notes private through the implementation
freeze and independent review. Seal both file digests before reveal.
The supplied instructions define the test population. A failure within
that fragment counts even if the solver cannot discharge a valid obligation.

The safe file requests a family. The mutant requests its concrete anchor,
so the same automatic selector can search for and verify a reachable
violation. There is one installed invocation per sealed file. A failed
induction attempt, a refusal, a deadlock, a type failure or a false
initial predicate cannot substitute for a transition reaching a false
user invariant. Keep the first outputs even on infrastructure failure.
No retries with edited source, proof hints or alternate strategies.

Keep #579 and #587 tied to their original manifests. Any M8 template
map needs independent revalidation before integration. The production
cost baseline is [tcommit](f0029-family-tcommit.md#marginal-cost), with
11 family-specific modules and 55 theorem declarations. Count structural
proof generation separately from the unautomated production obligations.
