# G4 M8 production evidence in the experimental driver

For [#549](https://github.com/vrai-lang/vrai/issues/549), an exit-0
[proof-only report](f0029-unified-driver.md) with a verified
`artifact.production` of schema `vrai.production-elab-safe/1` adds the
following [M4](f0029-family-publish.md) guarantee to parametric induction.

* For the literal exported graph and selected name, Lean proves
  `ElabSafe (Tr.Frontend.tr raw.1) raw.2`.
* For every positive N, it proves
  `ElabSafe (Tr.Frontend.tr (graphAt n)) "workers"`. Only the Worker
  labels vary. The original two-worker anchor, ordered invariant
  `State::recorded` and enabled deadlock policy are included.

This means successful elaboration, plainness and safety. The theorem
starts at the quoted graph. Source loading, export, quotation, CLI
binding and installation remain trusted. No Rust execution, signed
claim change or public graduation follows.

## Binding and refusal

The [driver](../../formal/experimental/f0029/production.py) pins the
SHA-256 of the reviewed publish fixture at M4 (`7bed1dd40`) in source.
Installation checks the retained bytes against that pin before export
or manifest creation. Computing tool pins and deciding eligibility
repeat the check and derive the file and graph digests from those bytes.
Changing the pin requires reviewing the new fixture alongside the proof.
Missing or inconsistent metadata fails with 150, even if the caller
would otherwise receive experimental evidence.

The driver also pins the SHA-256 of the canonical map of 40 installed
template names to source digests reviewed at `ec41e3544`. Installation
checks the map before writing the manifest. Verification checks both
the installed map and the actual proof inputs in the fresh work
directory, accounting for renamed modules. Updating the manifest alone
cannot authorize new proofs. The driver pins the
[endpoint check](../../formal/experimental/f0029/ProductionEndpoints.lean)
separately and includes it in the checker digest.

Match the CLI's source graph digest (entry,
source contents and import edges), canonical Surface JSON, selected
model and positive family. Record SHA-256 of the source bytes, source
graph, export, entire request including invocation and settings, Lean
binary and each proof template, plus the toolchain version and family
claim. JSON hashes use the supervisor's sorted compact ASCII encoding.
The existing checker pin covers the installed verifier and shared
modules. The outer receipt hashes the exact CLI request and artifact
packet. A saved artifact alone carries no authority.

Proposal supplies a candidate. Verification independently derives the
binding, rebuilds the request-specific proofs from the supplied export
in a fresh directory and audits the endpoints for only propext,
Classical.choice and Quot.sound. A mismatch, missing required evidence,
stale template, failed audit or verification stop fails closed (150).
Never retry a failed production verification as experimental.

Other inputs and installations without production support retain the
experimental route and its refusal rules. They cannot attach production
evidence. The existing `surface_and_core` scope and method stay unchanged.
Absence of the extra field means no production claim. An incomplete
result (15) has no receipt.

## Installed acceptance

Use the [pilot justfile](../../formal/experimental/f0029/justfile) in a
clean checkout. Render `experimental-production-check` with the absolute
delivery-v2 directory and an unused absolute output under `/private/tmp`.
Run the rendered Bash recipe from the pilot directory so the guard runs
outside just. It builds the two tools separately, builds the shared
modules and family gate, and passes **family/modules** to
`experimental-driver-install`. The smaller driver module set still
installs the original experimental capability.

For one experimental run, give `certify` the installation directory
(`driver` under the output directory). The defaults select
`fixtures/publish.spock`, `workers` and `Worker`. The recipe runs the
installed CLI directly. Save its JSON stdout unchanged. The receipt
digest is `evidence.receipt` and the extra claim is `artifact.production`.
No proof file or gate directory is needed at use time.

Give `experimental-production-recheck` the same installation, the saved
JSON file and a fresh output directory. It re-exports the fixture,
reconstructs the CLI packet and runs verification without proposal.
It refuses a report with only experimental evidence. Render these
recipes too when the lane guard must run outside just.

The installed check uses `--experimental-certify --family Worker` and
selects `workers` on the unchanged fixture. Verification rebuilds 35
additional production modules after the five family phases. A final
Lean check imports the result, uses `rawElabSafe` and `publishElabSafe`
at the two types above and audits their dependencies. The
`experimental-production-endpoints` gate imports this check against
the completed family gate. `DriverUniversal` includes the summed guard
time and maximum RSS for the production modules and endpoint check.
The installed templates are the existing M4 proofs, including the M5
shared assembly. Neither a compiled fixture nor user Lean is an input.

`experimental-production-test` saves the CLI report, reconstructed
packet and independent verifier output under `acceptance`. It requires
a matching replay and ten packet refusals. Six controls cover a missing
or zero source digest, a crossed graph, a changed retained file with
and without matching digests, and substitution before installation.
The last control checks that a newline leaves the export unchanged
but prevents installation. With an intact installation, appending that
newline to the caller's copy yields an experimental-only receipt.
Three more controls strip the proofs down to imports. Installation
must refuse stripped endpoints or a stripped checker. Replacing both
endpoints and updating the installed manifest must fail with 150.

`experimental-production-transport` substitutes only the guard in a
disposable install. It exercises the CLI, pins, template dependencies
and error handling but supplies no kernel evidence.
