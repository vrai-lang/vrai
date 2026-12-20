# Experimental finite receipt and every-N induction (#576)

The [bridge](../../formal/experimental/f0029/bridge/) consumes #585 at
`2bb1cc32a` and #576 at `81387b421`. It leaves the challenge result, the
installed checker, the engine restrictions and the source policies unchanged.
The first challenge remains a failure. No new claim is issued.

## Checkpoint 8

`F0029.Bridge.selectedAnchor` recomputes engine admission on the original export.
For `tcommit.spock` this is `three_rms`, carrier `RM`, three labels, a
single `State::consistent` request at slot zero, no generated predicates
and disabled deadlock checking. This calculation needs no Rust result.

`joint` takes an exact packet match and a proof of `Established` on that
packet. It obtains the indexed source receipt via `Established.receipt`.
Uniqueness of `Scope.admitted` identifies the classifier binding. Uniqueness
of `Machine.produce` identifies the actual checked structural input. The
comparison includes the full graph, model, options, occurrence numbers,
positions, expression spans and generated prefix. The original #585 alignment
retains the declaration sites. The receipt gives the production verdict
on this anchor. The independent `agreedEverySize` proof gives structural
safety and reader agreement for every positive size.

| Production obligation | Matched finite receipt | Arbitrary positive size |
| --- | --- | --- |
| Checker and translation | `Links` retains both checker passes, recorded state, empty effects, successful `trFull` and `Tr.accept` | Need an independent derivation for the resized graph |
| Plainness, assumptions, policy | `FiniteAt.translated` proves all three using #585 restrictions, the selected empty source assumptions and disabled policy | Reestablish from the translation and header |
| Initial outcomes | Open | Open |
| Ordered successors, multiplicity and faults on every value | Open | Open |
| Ordered generated and user predicate evaluations, including faults | Open | Open |

`Envelope.remaining` proves an equivalence between `Family.OutcomesAgree`
and exactly the three open equations once the first three fields hold.
A finite cover proves safety on reachable states. It gives no equality
of evaluator results on arbitrary states. The accepted translation at
one size also gives no substitution law at other sizes. The next step
is generated production correspondence. Keep the receipt as a separate
finite check. Do not use the receipt to infer an every-N result.

### Checks and reproduction

The [bridge justfile](../../formal/experimental/f0029/bridge/justfile)
uses a fresh private directory. `stage` takes a family build through
`DriverUniversal`, the two downstream receipt modules, the generic #585
verifier, the shared dependencies and the output directory. `leaf` takes
that output and a module name and prints a direct lane command. Use
`ReceiptAnchor`, `ReceiptSelection`, `ReceiptJoint`, `ReceiptControls`, `ReceiptPolicy` and
`ReceiptBoundary` in order. Run the emitted commands sequentially.

For each retained capture, `packet` takes the output, original packet path,
its SHA-256 and a fresh per-packet directory. Run its emitted command from
that directory. The executable result of `inspect` is diagnostic only.
Use `leaf` with that directory, `ReceiptExisting` and the corresponding
verified directory to check the two original Lost Update controls.
The consumer proves equality with the exact input of `Run.verified`.

The guarded checks used cached prerequisites. Both Lost Update packets
passed the same consumer and were rejected as the transaction commit
anchor. Eight packet changes per selection and eight binding changes
at the transaction commit anchor were rejected. All 20 printed axiom
reports used only `propext`, `Classical.choice` and `Quot.sound`.
The #585 gate originally supplied only these two Lost Update results.
An actual `three_rms` receipt still requires its own packet and full proof.
The host `capture` recipe takes an isolated B3 installation and a new
output directory. It stages the collector test in a private archive of
`eaf9880e8` and checks the input against the original source.

## Checkpoint 16

The receipt supplies none of the three evaluation equations, so the second
half uses generated correspondence. Both original development inputs now
reach `Generated.everyPositive` from positivity alone and
`Generated.originalVerdict` on the driver export.

| Input | Anchor | Ordered observations | Deadlock checking | #585 |
| --- | ---: | --- | --- | --- |
| `tcommit.three_rms` | 3 | `State::consistent` | Disabled | Selection, packet and rows proved. Full receipt outstanding |
| `bounded_publish.workers` | 2 | Generated 0..=1 check, then `State::recorded` | Enabled | `enabledExcludesReceipt` proves that `Established` is impossible for this graph and selection |

### Dependency boundary

1. The installed structural derivation supplies `FamilyInductionEvidence`.
   It identifies the emitted structural model and proves source safety.
2. `ReceiptGenerated` runs `Tr.accept` at size two to propose a model.
   `ReceiptPattern` abstracts the carrier on both sides. The #578 rules
   check action and predicate templates. Specialization proves
   `OutcomesAgree` at every positive size against the proposal, including
   order, multiplicity and faults on arbitrary values. The kernel checks
   the shapes and comparison independently of the executable proposal.
3. `ReceiptRealized` uses the existing `FamilyFrontend` dependencies through
   `acceptedFull`. The kernel checks the specialized proposal against the
   actual model at arbitrary size. This prevents a coincidental match at
   size two, including mistaking a constant set for the varying domain.
   `Family.frontend_safe` then transfers structural safety. This path has
   no Rust premise and imports neither `FamilyAgreement` nor `FamilyElabSafe`.
4. Separately, `F0029.Bridge.consistent` in `ReceiptConsistency.lean`
   takes `AtAnchor p` and `Established p r`. It identifies the translated
   model at that size and proves the result must be a closure. It gives
   no evidence that such a Rust run exists.

The same four bridge modules needed zero per-family edits. Direct
`Frame.selectInput` projections replace reductions through the entire
structural checker at existing G4 body and reference lookups.
`syntaxSelection` proves the two headers equal. This addressed failures
to infer the body, helper and call introduction rules after the frame
change. It did not change the checker, translation rules or frozen inputs.

The remaining obligation for a new shape is `Generated.Realized n` for
every positive `n`. It requires a successful production `Tr.accept` on
the resized graph and identity of its model with the specialized proposal.
The current proof still selects existing family derivations for declarations,
body checking, recording, translation of actions and predicates, and full
assembly. Neither source safety nor a finite cover generates those derivations.
The proposal comparison also requires empty assumptions, a plain model and
successful template checks. This is a research consumer for the installed
driver. The installed strategy does not issue these production theorems.

### Checks and costs

After `stage`, use `translation` with the output directory and family
(`tcommit` or `bounded_publish`). A completed first directory can be the
optional third argument for reuse of common dependencies. For each listed
module in order use `translation-leaf` and run the emitted direct command
from the output directory. Then use `leaf` from the bridge directory for
`ReceiptPattern`, `ReceiptGenerated`, `ReceiptRealized` and
`ReceiptGeneratedControls`. For the transaction commit build with the
checkpoint 8 modules, add `ReceiptConsistency`. For the bounded build,
add `ReceiptPolicy` and `ReceiptEnabled`.

| Four shared bridge modules | Sum of guarded wall seconds | Largest leaf RSS, GiB | Axiom reports |
| --- | ---: | ---: | ---: |
| Transaction commit | 4.90 | 1.19 | 10 |
| Bounded publish | 4.47 | 1.08 | 10 |

These are incremental measurements on cached prerequisites. They exclude
production translation dependencies, installation and Rust execution.
The translation lists needed 88 leaves for transaction commit and 34
additional leaves for bounded publish after common reuse. Both builds
rejected policy inversion, deleting the observation list and inserting
an extra occurrence. Including the two receipt-specific conclusions gives
22 additional axiom reports, all within the standard three. Both original
Lost Update consumers passed again after sharing the policy proof.
No installed or blind run was performed for this step.

### Subsequent host capture

The B3 host capture on `b480220ca` returned 34 distinct states, 94 generated
states and depth 7. The SHA-256 of `rust-run.json` was
`0a47774f8bc6d7435f63e2833e4c7fa5b60dd8a7645ad8ecef4818b7d97b7a8f`.
The executable `inspect` reported `.closure 34`. Separately, the unchanged
`RustSearchKernel.checked` proved the component checks in 16.20 seconds
with 7.23 GiB peak RSS. `ReceiptMatched` proves that both quotations use
the same packet, binds the selected export and ordered request, rejects
eight changes, and identifies the model used by the row proof with the
accepted G4 translation at the anchor. All nine additional axiom reports
were within the standard three.

The host recipe `verify-capture` takes the built transaction commit bridge
directory, capture path, digest and a fresh output directory. It rechecks
these proofs only. `complete` still needs plain-mode checker success and
`Inventory` on the recorded state to construct `FiniteAt`. The recorded
pass itself is proved. The #585 full gate fixes the Lost Update method
schedule in `RustSearchFront.schedule` and its inventory proof uses that
instance. Running that gate on this packet cannot supply the missing proofs.
No typed `Established` or `ReceiptFor` is claimed for transaction commit.
