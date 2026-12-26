# Independent bounded paths with step properties (experimental)

[Snapshot order](../../../../../../spock/examples/snapshot_order.spock)
asks for two independent possibilities under a deadline. Each can use two
moves. Every changing edge, including edges on neither path, must also
preserve an existing snapshot.

[BoundedChoices.lean](BoundedChoices.lean) tries the current state and
then changing edges under each `possibly` deadline. It uses the smaller
of that deadline and the existing symbolic depth. A successful prefix
extends to an onward run, and its number of changes is at most its length.
The search can revisit a state and does not build a closure or rule out a
goal by exhausting its budget. The formula check handles conjunctions,
bounded existential witnesses and the earlier local checks.

[RecordSteps.lean](RecordSteps.lean) uses the source binder reader for
the domain of each supported field separately, including variants with
finite payloads. The checker splits symbolic values on demand. It requires
all starts and successors to fit and checks range slots, diagnostics and
atom totality. It skips step predicates only on proved equal states and
otherwise checks the entire list on the ordered pair of states.

[OrdersCheck.lean](OrdersCheck.lean) binds both proofs to the existing
`SafeW` statement. Unsupported constraints, refinements and invariant
slots stay open. The parser export and correspondence to Rust remain
outside the theorem. This experiment is for the f0 source driver and
does not affect the ledger.

Use `just orders` with the [arguments of `just prove`](README.md#checking-a-request).
`just orders-proofs` takes the first four arguments. `just orders-engine`
takes a release Spock binary. The [controls](orders.spock) test a tighter
deadline, a second step property away from both witnesses and an
out-of-range successor.
