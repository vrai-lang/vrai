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

The trusted production installation pins the unchanged publish source
and its capture-mode export. Match the CLI's source graph digest (entry,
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
