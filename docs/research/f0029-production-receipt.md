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
Both paths import each checker in its own gate, install from
`family/modules` and run `experimental-production-test`.

Render `certify` with the installation directory, source, model and
carrier. The defaults select `fixtures/publish.spock`, `workers` and
`Worker`. For tcommit supply `../../../spock/specs/tcommit.spock`,
`three_rms` and `RM`. For bounded publish supply
`fixtures/bounded_publish.spock`, `workers` and `Worker`.
Save the installed CLI's JSON stdout unchanged.
No proof file or gate directory is needed at use time. Render
`experimental-production-recheck` with that installation, the saved
JSON and a fresh directory. The program in the settings digest includes
the canonical source path. Replay defaults to the reviewed file in this
checkout. If certification used a copy elsewhere, supply its original
path as the fourth argument. Replay re-exports the file, reconstructs
the CLI packet and verifies it without proposal.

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

## Marginal code

Counts below use physical lines in the family registration in
`production.py` and the corresponding endpoint file, including blank
lines. They exclude shared machinery, test fixtures and the existing
M4–M6 proofs. Count template reuse by identical SHA-256 in the installed
maps, adding families in table order. The five induction templates are
included. All three share 25 identical templates.

| Family | Registration lines | Endpoint lines | Templates | Reused | Additional |
|---|---:|---:|---:|---:|---:|
| publish | 10 | 22 | 43 | 0 | 43 |
| tcommit | 13 | 27 | 38 | 26 | 12 |
| bounded_publish | 11 | 36 | 43 | 39 | 4 |
