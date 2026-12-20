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
`ReceiptAnchor`, `ReceiptSelection`, `ReceiptJoint`, `ReceiptControls` and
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
