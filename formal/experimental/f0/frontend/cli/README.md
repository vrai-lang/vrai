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
`expect` never supplies evidence. Nonempty constraints and bounded-key
table proofs are outside the supported canonical profile.

The trusted checkout supplies Python 3, elan's selected Lean toolchain,
templates and Rust parsing. The theorem starts at the decoded source graph.
The first invocation builds 57 shared modules under
`~/.cache/spock-source/<checkout hash>`. Later runs compare the compiler,
source and entire library inventory against the local unsigned manifest.
Remove the affected checkout cache to rebuild after drift. This detects
stale files assuming a trusted local account and manifest.

Each job creates a fresh private directory. Lean reads the graph and name,
selects symbolic induction when supported, otherwise proposes a finite
witness (up to 512 states, reducible with `--experimental-source-limit`).
A failed attempt ends the job. Each Lean process has a 45 second timeout
and a 4096 MiB Lean memory budget. `Verify.lean` proves `SourceDraft.Claim`
with the canonical reader, ordered scope and pending obligations.
`Audit.lean` re-reads the inputs, checks the imported theorem against them,
reconstructs the evidence, checks engine dependencies and excludes legacy
imports, search dependencies and nonstandard axioms. Only a successful
second process and matching inputs and packet can release a conclusion.

## Verification record

Run `just exercise` here with absolute paths to the feature-enabled binary
and `surface_ast_dump`. Only the inter-process audit controls use the dump
helper. The CLI parses files directly. Observed single-invocation wall
seconds with Lean 4.37.0 and a debug CLI, including both Lean reads, follow.
Cold runs each start in an empty home cache. Warm runs reuse only shared
modules. The default Cargo tests ran concurrently.

| Model | Engine | Result | Cold | Warm |
| --- | --- | --- | ---: | ---: |
| lost_update::one_proc | finite | verified-full | 37.216 | 1.700 |
| lost_update::two_procs | finite | refuted, five states, slot 0 | 34.809 | 1.882 |
| fair_recovery::unfair_parking | induction | verified-projected | | 2.072 |
| projected::demo | finite | verified-projected | | 1.854 |
| two_phase_handshake::mc | induction | verified-full | | 4.478 |
| hour_clock::hc | induction | verified-full | | 5.597 |
| asynch_interface::three_data | induction | verified-full | | 4.998 |
| tcommit::three_rms | induction | verified-full | | 5.300 |

The four full induction proofs exceeded the 2–3 second warm target.
The projected induction example excludes fairness at 3, properties at 4 and expect
at 5. The refinement fixture excludes refines at 3 and records the pending
`base` via `State::observe` obligation. Both lost-update roots used 5,791
constants each and the projected induction root used 5,891. Each imported 1,150 modules,
with zero legacy constants or imports and only `propext`, `Classical.choice`
and `Quot.sound`.

Changing the one-process write from +1 to +2 refuted slot 0 in three states.
Missing consent, nonempty constraints, a bounded table key, a one-state limit and a changed cached
module all returned unverified. Replacing the witness or transplanting the
two-process theorem and packet into the one-process job failed the second
Lean read. No control issued a receipt.
