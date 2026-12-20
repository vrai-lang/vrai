# G4 M8.2 production evidence in the experimental driver

For [#549](https://github.com/vrai-lang/vrai/issues/549), an exit-0
[proof-only report](f0029-unified-driver.md) with a verified
`artifact.production` of schema `vrai.production-elab-safe/2` adds two
Lean guarantees to parametric induction. The literal export satisfies
`ElabSafe (Tr.Frontend.tr raw.1) raw.2`. Every positive N satisfies
`ElabSafe (Tr.Frontend.tr (graphAt n)) model` for the selected model.
Only the carrier labels vary.

| Reviewed entry | Model | Carrier | Anchor | Ordered invariants | Generated predicates | Deadlock |
|---|---|---|---:|---|---|---|
| [publish.spock](f0029-family-publish.md) | workers | Worker | 2 | State::recorded | none | enabled |
| [tcommit.spock](f0029-family-tcommit.md) | three_rms | RM | 3 | State::consistent | none | disabled |
| [bounded_publish.spock](f0029-family-generated.md) | workers | Worker | 2 | State::recorded | (declared types) | enabled |

The generated list precedes the ordered user occurrences. Bounded
publish checks the inclusive stamp range 0 through 1 in slot 0. Its
user occurrence 0 is in slot 1. The two publish fixtures agree on the
model name, family, anchor, user request and deadlock setting. Only
the exact reviewed graph can select its generated predicate and proof.

This means successful elaboration, plainness and safety. The theorem
starts at the quoted graph. Source loading, export, quotation, CLI
binding and installation remain trusted. No Rust execution, signed
claim change or public graduation follows.

## Binding and refusal

The [driver](../../formal/experimental/f0029/production.py) pins each
reviewed file, canonical Surface export, proof template map and
endpoint checker by SHA-256 independently of installation. Installation
checks the retained bytes before issuing a manifest. Computing tool pins
and deciding eligibility repeat the checks and derive source graph
digests from the retained files, including the entry and import edges.
Changing a pin requires reviewing the input alongside the proof.
A missing or inconsistent manifest fails with 150 even if the caller
would otherwise receive experimental evidence.

The canonical map is keyed by logical module name. The maps use the
accepted M6 gate at `0af97cf6b` plus `DriverUniversal`.
Each compilation uses a fresh directory. The verifier
checks both the installed templates and the inputs copied under the
module names expected by that family. The separately pinned
[publish](../../formal/experimental/f0029/ProductionEndpoints.lean),
[tcommit](../../formal/experimental/f0029/TcommitEndpoints.lean) and
[bounded publish](../../formal/experimental/f0029/BoundedEndpoints.lean)
checkers import the compiled results, require both named endpoints at
the expected types and audit dependencies for only propext,
Classical.choice and Quot.sound. All three check `slotAgreement`.
Bounded publish also checks the two ordered production terms, the
generated induction predicate, user index and deadlock policy via
`stampSlots`.

Version 2 records the entry, model, carrier, anchor, every-positive-N
claim, ordered declared and generated predicates, deadlock policy,
checker name and digest. The kernel-produced subject must agree on
these settings, including the generated count, label stem and empty
auxiliary and assumption lists. The receipt also binds the source,
graph, export, entire request including invocation and settings, Lean
binary, toolchain version and template map. JSON hashes use the
supervisor's sorted compact ASCII encoding. The installed checker pin
covers the verifier and shared modules. The outer receipt hashes the
exact CLI request and artifact packet. A saved artifact alone carries
no authority. A version 1 receipt cannot satisfy version 2 verification.

During certification the Rust CLI computes the settings digest. During
saved-report replay the supervisor independently reconstructs the
[CLI settings](../../spock/crates/spock/src/certified_strict/proof.rs)
from a fresh uncached `--ir-json` export, the pinned Surface export and
the reviewed family. This includes invariant declaration spans, mandatory
checks, domain, limits and the single automatic attempt. The CLI hashes
compact sorted UTF-8 JSON. Both the saved identity and the selected
attempt must match that digest before the verifier runs. Recomputing
the request and receipt hashes cannot authorize different settings.
The bare kernel packet lacks the original absolute source path, so the
saved-report check requires the source independently of the packet.

Proposal supplies a candidate. Verification independently derives the
binding and rebuilds the proofs from the supplied export. A mismatch,
missing evidence, stale template, failed audit or verification stop
fails closed (150). Never retry failed production verification as
experimental. Other inputs and installations without production support
retain the experimental route. They cannot attach production evidence.
The `surface_and_core` scope and method stay unchanged. Absence of the
extra field means no production claim. An incomplete result (15) has
no receipt.

## Installed acceptance

Use the [pilot justfile](../../formal/experimental/f0029/justfile) in a
clean detached checkout. Render `experimental-production-check` with the
absolute delivery-v2 directory and an unused absolute output under
`/private/tmp`. Run the rendered Bash recipe from the pilot directory
so the guard runs outside just. To reuse an accepted base, render
`experimental-production-accept` with the absolute lane runner, the
base containing `family` and `tools`, and a fresh output directory.
For an M6 base containing `gate` and `tools`, supply `gate` as the fourth
argument. Earlier module sets lack the generated stamp checks.
Both paths import each checker in its own gate, install from the
selected base's `modules` directory and run `experimental-production-test`.

Render `certify` with the installation directory, source, model and
carrier. The defaults select `fixtures/publish.spock`, `workers` and
`Worker`. For tcommit supply `../../../spock/specs/tcommit.spock`,
`three_rms` and `RM`. For bounded publish supply
`fixtures/bounded_publish.spock`, `workers` and `Worker`.
The recipe checks the original path before resolving it. A regular
file followed by `/..` fails. A directory symlink followed by `/..`
selects the parent of the symlink target.
Save the installed CLI's JSON stdout unchanged.
No proof file or gate directory is needed at use time. Render
`experimental-production-recheck` with that installation, the saved
JSON and a fresh directory. The program in the settings digest includes
the canonical source path. Replay defaults to the reviewed file in this
checkout. If certification used a copy elsewhere, supply its original
path as the fourth argument. Replay checks the original spellings of
the report and source paths before normalizing either one. Appending
`/` or `/.` to a regular file fails before output creation. Replay
re-exports the source, reconstructs the CLI packet and verifies it
without proposal.

The gate saves publish under `acceptance` and each further family under
its source stem there. Each directory contains the CLI report, packet,
independent verifier output and `metrics.json`. Verification seconds
include the verifier process and guard waits. Guard seconds sum the
reported Lean times, including production checks in `DriverUniversal`.
Peak bytes are the largest reported leaf RSS.

Controls include substituted fixtures, stripped endpoints and checker,
matching replacement digests, altered requests and policies, stale
templates, dropped obligations, downgrade and both directions of
cross-family substitution. An added newline in the caller's copy
keeps experimental evidence only. Ordinary Rust checks compare the
same executable with and without its supervisor, ignoring elapsed
time. Both runs use `--no-cache` and reject cached verdicts independently.
`experimental-production-transport` substitutes only the guard
in a disposable install and supplies no kernel evidence.

## M8.2 measurements

One detached `experimental-production-accept` run at `5b86b97d7` on
Apple silicon used the accepted M6 base at `0af97cf6b`, Lean 4.37.0,
one Lean thread and a 16 GiB guard. All three automatic requests selected
parametric induction on the first attempt. Each replay returned the
original receipt and conclusion. The six endpoint axiom reports listed
only `propext`, `Classical.choice` and `Quot.sound`.

| Family | CLI wall (s) | Replay wall (s) | Lean during replay (s) | Replay peak RSS (MiB) |
|---|---:|---:|---:|---:|
| publish | 100.53 | 89.17 | 59.31 | 1,500.80 |
| tcommit | 115.27 | 71.26 | 62.15 | 1,333.62 |
| bounded_publish | 60.15 | 51.81 | 44.56 | 1,498.58 |

CLI wall time includes proposal and the first verification. Replay wall
time covers a separate verifier invocation after packet reconstruction,
including process startup and guard waits. Both times depend on host
load. The settings and path checks added after this run precede the
replay timer. The proof templates and timed verification code remained
unchanged through `2173feae1`.

Later runs show how much elapsed time can vary. At `e2340e44b` the
tcommit replay took 268.75 s, including 75.08 s of guarded Lean time,
with 1,334.17 MiB peak RSS. At `a27a932d3` the publish CLI took
356.45 s to certify. The table gives observations from one complete
run, with no latency guarantee.

The `5b86b97d7` gate rejected 81 corruptions, including 16 cross-family cases.
The transport run at `2173feae1` rejected 89, adding three resealed
settings cases, a traversal through a regular file and four malformed
replay paths. A separate control confirmed that `..` after a directory
symlink selects the target's parent. These transport checks used the
real CLI with a Lean process double.

In the detached run at `a27a932d3`, the installed Rust executable was
byte-identical to the M6 executable. The uncached ordinary checks
returned the same output with and without the supervisor, apart from
elapsed time. Each publish model generated nine states and visited four
distinct states, reaching depth three. Tcommit generated 94 states and
visited 34 distinct states, reaching depth seven.

## Marginal code

Counts below use physical lines in the family registration in
`production.py` and the corresponding endpoint file, including blank
lines. They exclude the shared registry and verifier, the one gate call
per family, tests and existing M4–M6 proofs. Reuse counts identical
SHA-256 digests in the installed template maps, adding families in
table order. The five induction templates are included. The endpoint
checker has its own pin.

| Family | Registration lines | Endpoint lines | Total lines | Templates | Reused | Additional |
|---|---:|---:|---:|---:|---:|---:|
| publish | 10 | 22 | 32 | 43 | 0 | 43 |
| tcommit | 13 | 27 | 40 | 38 | 26 | 12 |
| bounded_publish | 11 | 36 | 47 | 43 | 39 | 4 |

Of 59 distinct templates, 25 are common to all three. Bounded publish
adds four templates under the logical names `FamilyBoundLookups`,
`FamilyColumn`, `FamilyChecks` and `FamilyStampSafe`. Adding it required
no change to `driver.py`. The integration still requires reviewed family
proofs, pins and an endpoint checker for each new family.

## #587 template revalidation

`experimental-production-pins` follows the portable verifier's imports
and compares the resulting maps with the driver's file reader. The
test needs local Git objects for the M8 baseline `545d60136` and #587
at `f1313cc98`. Substituting only `ParametricInput.lean` reproduces
both historical maps. The production and portable readers pin the
reviewed repair at `c8dd16959`. The two historical fingerprints
live only in the test. Each family rejects all six mismatched pairs
of pins and template versions. A one-byte edit to `DriverUniversal.lean`
also fails under each of the three matching pins.

| Family | Templates | M8 prefix | #587 prefix | Reviewed repair prefix |
| --- | ---: | --- | --- | --- |
| publish | 43 | `99f1bb2779a4` | `7ea5974ff7f7` | `769362477abd` |
| tcommit | 38 | `26c22a84a50a` | `4f4df8537ceb` | `7dd5a2ea2432` |
| bounded_publish | 43 | `af30bcffc394` | `77f82ab9b949` | `496704df297a` |

A matching map only establishes input identity. The candidate template
projects `header` through `checked.source.frame.header`. The installed
proof's `FamilyDispatcher.nextProof` stops at its first `bodyStep`
on all three graphs. Independently, the publish `expectedFamily`
statement reaches 15 additional project modules through `graphAt`.
The #520 statement audit rejects the dependency on `ModelSource`.

The repair keeps `Frame.select` on the raw request for all three public
family statements. A private `headerAgreement` theorem checks equality
with the compact projection of the evidence header by kernel reduction.
Only a nonempty assumption inventory can take the alternative projection
when the legacy parser fails. The production path still requires
`assumptions = .absent` through `exactAt`. The endpoint statements,
heartbeat limits and #520 dependency policy are unchanged.

To reproduce the dispatcher check, give
`experimental-production-pin-probes` the lane runner, an M8 installation's
`proof-only/modules` directory and a fresh output path under `/private/tmp`.
Run each generated `guarded.sh` outside just, sequentially. Each
`<family>-m8` and `<family>-587` pair uses the same reviewed export and
selector. Both compile through `FamilyPasses`. Only the M8 baseline passes
`FamilyDispatcher` in that pair. The third script, `<family>-repair`, uses
the checkout's template on the same input and compiles through the
production endpoint. These scripts isolate the shared template change
from the other family changes in #587 and cannot issue receipts.

For an installed recheck, render `experimental-production-refresh`
with the lane runner, a trusted M8.2 installation and a fresh output
path under `/private/tmp`. Run the rendered script outside just. The
seed supplies the CLI, exporter and graph-independent modules. The
recipe installs the checkout's driver and proof sources, runs the
production gate and projects the three accepted packets into
`reports/`. A failed gate stops before projection. For a separate
cold portable build, give the [portable](f0029-portable-report.md)
`cohort` recipe the runner, a new directory and this run's
`acceptance/` directory. Its producer tests require byte equality
with the checked-in examples before the independent reader runs.
