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

## Checkpoints 5–8 · Reassessment

The [shared bridge](../../formal/experimental/f0029/challenge/FamilyInductionEvidence.lean)
uses uniqueness of the successful `produce` result to identify the checked
model from #587 with the one proven safe by induction. It transports
source safety through `ModelAgreement.safety` to the emitted model.
`structuralEverySize` takes only a size and positivity. It returns
`Exact` and `StructuralSafety` for that very `instanceAtSize`, including
size, `Result`, full agreement and `Safe (emittedModel n)`.
`structuralAnchor` joins the original export to the result projected
onto the actual request list, retaining the header. Load readiness,
fault-free nonempty initialization, preservation and local safety come
from induction. No second initialization proof is required.

There are zero handwritten family-specific terms or hypotheses in this
bridge. Remaining input obligations are the fragment and the inductiveness
of all requested properties together, including any generated bound.
Record induction reasons over arbitrary encoded columns. For instance,
an enumeration column cannot be assumed to equal one of its constructors
without a proved restriction. Progress uses the sufficient fixed-actor
test from the sheet. A failed proof leaves an obligation open. The
single-map regression has a different shape (one doubly universal
request and deadlock disabled) outside the author's record fragment.

The [development gate](../../formal/experimental/f0029/challenge/justfile)
uses the `cohort` recipe with absolute paths to the lane runner, current
driver modules, exporter and a fresh output directory. It pins mise
Python 3.14.7 by versioned path and digest. The stage chooses development
templates explicitly to test both interfaces. It does not exercise
automatic selection. The host must supply current `RecordGenerator`.
The first bounded run refused an integer column because the old G4
cache predated M6. Rebuilding that module from this branch in a private
directory fixed the mismatch without altering the cache or any pins.

| Input | Guarded leaves | Preservation goals | Wall s | Last five leaves s | Peak bytes | Axiom reports |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| publish | 9 | 1 | 13.260 | 5.634 | 1,087,799,296 | 15 |
| bounded publish | 9 | 1 | 9.147 | 4.441 | 1,109,934,080 | 15 |
| tcommit | 9 | 3 | 13.219 | 5.946 | 1,178,681,344 | 19 |

These are direct sequential lane runs with the current generator, cached
dependencies and a fresh directory per input. Peak is the largest leaf
RSS. The last five leaves check action, start, predicates, model and
the joint conclusion. The separate `readings` check passed on the
captured outputs, including all 49 reports with only `propext`,
`Classical.choice` and `Quot.sound`. No host acceptance, installation,
independent protocol result or production certification is counted here.

Proceed to installed integration after review. Require evidence before
claim emission in proposal and verification. Preserve complete phase
accounting in Rust and the independent report reader. Test automatic
selection on development files before freezing. The production gap
above remains unchanged.

## Checkpoints 9–11 · Installed proof path and development audit

Both passes of the [driver](../../formal/experimental/f0029/driver.py)
now compile the four evidence templates and the bridge after
`ParametricStep`. [DriverUniversal](../../formal/experimental/f0029/DriverUniversal.lean)
requires the structural conclusion and production **reader** agreement
for the same instance. Its anchor result follows from `structuralAnchor`.
No branch consults a protocol name. The experimental Rust verifier and
the independent capture reader expect all ten verification phases in
order. A regression checks the peak of a newly added phase and rejects
the old five-phase report, swapped phases and a duplicate.

Direct guarded runs checked the following development graphs. Times
sum one probe and one copy of each of the ten proof leaves. The first
three rows include the previous nine-leaf measurements. Logs were
checked by `readings`. The reported costs exclude the CLI, export,
installation and second pass.

| Input | Anchor | Generated / declared | Deadlock | Wall s | Peak bytes | Axiom reports |
| --- | ---: | ---: | --- | ---: | ---: | ---: |
| publish | 2 | 0 / 1 | on | 19.305 | 1,087,799,296 | 17 |
| bounded publish | 2 | 1 / 1 | on | 11.464 | 1,109,934,080 | 17 |
| tcommit | 3 | 0 / 1 | off | 15.949 | 1,178,681,344 | 21 |
| strengthened prepared | 3 | 0 / 4 | on | 48.818 | 1,809,203,200 | 17 |

All four probes returned candidate. The 72 axiom reports used only
the standard three. The guarded `spock-cli` phase regression passed
with 68 unrelated tests filtered. Its build took 68 seconds with
1.25 GiB peak tree RSS. These direct results do not measure automatic
selection or ordinary Rust performance.

For a clean detached checkout the [host gate](../../formal/experimental/f0029/challenge/justfile)
recipe `development` creates a private installation and results directory.
It runs each safe input with the carrier only and the premature-commit
mutant at its anchor with no strategy or witness. The
[development reader](../../formal/experimental/f0029/challenge/development.py)
checks automatic selection, single attempts, scope, ordered requests,
source graph, verifier phases and receipt binding. It requires a one-step
refutation of `State::all_prepared` at occurrence and slot 1.
The chosen input is the four-request `prepared.spock` from #574.
The original one-request `tcommit.spock` is a separate regression.

## Checkpoints 13–16 · Installed challenge freeze

The clean detached `development` gate at
`33c143177c0bb3a7e9cc387c4af518e8f2847e67` passed in 483 seconds.
Automatic selection certified all four structural families and verified
the premature-commit violation in one transition. The timing regression
recovered the original publish packet byte for byte. This is evidence
for the experimental structural path. Production agreement remains open.

The driver and protocol are frozen at that same revision. The private
manifest `freeze576.json` sits beside the installed driver directory.
Its lock equals the host gate's original installation lock. The manifest
pins 186 installed files, including 24 templates and 157 project objects,
plus 157 corresponding sources, 18 harness inputs and six external tools.

| Input | SHA-256 |
| --- | --- |
| Manifest | `65139d3e7542763413dc798198695cf828a31cedc0b47b0a27a9afb161523e4a` |
| Installed CLI | `07b47e33cef2bbfffebfd1eddfd7b1842d89225bd2b3a1b0ab7e69dcc3807ade` |
| Exporter | `c804e4babbba9cc0c8ce6c586ec397b77736051670f0e7ef8e7cd258cf60a38e` |
| Challenge justfile | `74caa72219329b6bb0c30bc82d2cd9919f9d07547062028712a75c61437999bd` |
| Capture and scoring | `5da9d9a12b62bc89bf0477410f05eac3991876fc3919809291e45ac7766e7c58` |

The three preparation tests passed. Each public development graph
matched its anchor and requests. All 16 changes to carrier, anchor,
policy or request multiplicity were rejected. The manifest passed
`verify` before disclosure. Independent review precedes the first run.

* [The inventory](../../formal/experimental/f0029/challenge/freeze.py)
  records the absolute installation, 24 installed Lean templates, the
  supervisor, every project object and corresponding source, CLI and
  exporter, toolchain, runner, guards, versioned Python, just, author
  sheet, harness, driver and protocol revisions and both command shapes.
  The installer flattens template paths. Check the installed bytes against
  their original source locations. Hashing cached objects records their
  identity without proving how they were built.
* In the [challenge justfile](../../formal/experimental/f0029/challenge/justfile),
  `preparation` checks commands and digest refusals with public data.
  `request-test` takes one development proof directory. After host
  acceptance, `freeze` takes the canonical installation directory, full
  installed driver revision and a new external manifest path. Record the
  manifest SHA-256 separately. `verify` takes the manifest and that digest.
* The coordinator supplies the sealed SHA-256 of each original file,
  model and carrier. The `trial` arguments in order are manifest, manifest
  digest, model, carrier, canonical safe file, safe digest, canonical
  mutant file and mutant digest. Use absolute paths. The
  [capture](../../formal/experimental/f0029/challenge/trial.py)
  checks both inputs before either run. It exclusively creates
  `challenge576-first` beside the installed driver directory, invokes the
  original files in order and retains source bytes, commands, stdout,
  stderr, exit status, wall time and peak RSS. Record the printed capture
  digest. An existing directory stops execution, even after interruption.
  The public development continuation recipe has no role in this trial.
* `score` takes manifest, manifest digest, capture digest and a fresh
  separate output directory. It reconstructs the receipt packets from
  the retained outputs and re-exported bytes. It does not invoke
  certification. Require automatic family success, an automatic finite
  counterexample at the same anchor with the same requests and policy,
  and a changed state reaching a false user invariant. Report any other
  result as observed. Separately compare the actual mutation and failed
  occurrence with the author's sealed explanation. No retry or repair
  changes the first result.
