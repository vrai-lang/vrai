# Experimental unsigned source checks

Use `just build` here for a checkout-local `spock` with the
`experimental-source-certificate` Cargo feature. The default build omits
the options. From the repository root, select one source and one model
with `spock check spock/specs/lost_update.spock --model one_proc --experimental-source-certificate`.
This path bypasses suite grading and rejects other explicit check options.
It emits a single unsigned experimental JSON result and persists no receipt.
No installation, signed statement or production issuer is involved.

| Result | Exit | Meaning |
| --- | ---: | --- |
| verified-full | 0 | State safety with no omitted settings |
| verified-projected | 0 | State safety under explicit `--experimental-allow-projection` consent |
| refuted | 1 | Checked violation with scope, diagnosis and trace length |
| unverified | 15 | No conclusion, with reason and scope when available |

Clap syntax errors retain exit 2. Omissions give setting names and zero-based
positions after linking and inheritance. Pending refinements additionally
give the target and mapping paths. No excluded request is discharged, and
`expect` never supplies evidence. Nonempty constraints remain unsupported.
The merged canonical evaluator supports bounded keys, including the
projected `increment_racy` model.

The trusted checkout supplies Python 3, elan's selected Lean toolchain,
templates and Rust parsing. The theorem starts at the decoded source graph.
The first invocation builds 59 shared modules under
`~/.cache/spock-source/<checkout hash>`. Later runs compare the compiler,
source and entire library inventory against the local unsigned manifest.
Remove the affected checkout cache to rebuild after drift. This detects
stale files assuming a trusted local account and manifest.

Each job creates a fresh private directory. `Propose.lean` reads the graph and name,
selects symbolic induction when supported, otherwise proposes a finite
witness (up to 512 states, reducible with `--experimental-source-limit`).
A failed attempt ends the job. Each Lean process has a 45 second timeout
and a 4096 MiB Lean memory budget. `Verify.lean` proves `SourceDraft.Claim`
with the canonical reader, ordered scope and pending obligations. It reads
the proposed witness as data and has no search imports.
`Audit.lean` re-reads the inputs, checks the imported theorem against them,
reconstructs the evidence, checks engine dependencies and excludes legacy
imports, search dependencies and nonstandard axioms. Only a successful
audit with matching inputs and packet can release a conclusion.

## Verification record

Run `just exercise` here with absolute paths to the feature-enabled binary
and `surface_ast_dump`. Only the inter-process audit controls use the dump
helper. The CLI parses files directly. Observed single-invocation wall
seconds with Lean 4.37.0 and a debug CLI, including proposal, proof and audit, follow.
Cold runs each start in an empty home cache. Warm runs reuse only shared
modules. All 33 inputs pinned by the
[unsigned profile](../review/pins.json) matched the checkout. These demos
exercise a subset of its 47 applications.

| Model | Engine | Result | Cold | Warm |
| --- | --- | --- | ---: | ---: |
| lost_update::one_proc | finite | verified-full | 35.123 | 2.212 |
| lost_update::two_procs | finite | refuted, five states, slot 0 | 34.144 | 2.567 |
| fair_recovery::unfair_parking | induction | verified-projected | | 3.190 |
| projected::demo | finite | verified-projected | | 2.412 |
| increment_racy::two_threads | finite | verified-projected | | 5.453 |
| two_phase_handshake::mc | induction | verified-full | | 5.937 |
| hour_clock::hc | induction | verified-full | | 5.416 |
| asynch_interface::three_data | induction | verified-full | | 6.406 |
| tcommit::three_rms | induction | verified-full | | 5.670 |

Both lost-update checks met the 2–3 second warm target. The induction
examples and the bounded-key check exceeded it.
The projected induction example excludes fairness at 3, properties at 4 and expect
at 5. The refinement fixture excludes refines at 3 and records the pending
`base` via `State::observe` obligation. Both lost-update roots used 5,733
constants each and the projected induction root used 5,800. Each imported 1,150 modules,
with zero legacy constants or imports and only `propext`, `Classical.choice`
and `Quot.sound`.

Changing the one-process write from +1 to +2 refuted slot 0 in three states.
Missing consent, nonempty constraints, unsupported `increment_locked`,
a one-state limit and a changed cached module all returned unverified. The audit
rejected a changed witness and a transplant of the two-process theorem,
candidate and packet into the one-process job. No control issued a receipt.
