# Experimental installed proof checker (#557)

## Human review record (#577)

Josh's decision, relayed on 2026-12-22, was **“approved”** for
`vrai.proof-source/2` at `0d7a6075e46e363b41575ab05a563f479bc1e8ef`.
This records the decision on the [frozen proposal](../contract-v2/README.md).
Its two closed statements in `ProofSource.Run` are

```lean
verified : Certifies original target capture
sourceReading : Admitted original target capture ∧ SourceSem.Safe original target
```

Approval covers decoded-source safety for exactly the four original packets
listed in that revision, with zero dependencies on `Pipeline.Surface.Tr` or
`Pipeline.Surface.Verify` and the exact 80-module statement allowlist
`995be470da3b093acc4939e6ee76e8b60be05a6197336dc8c2416e036bf8797b`.

| Source under spock/specs | Target |
| --- | --- |
| two_phase_handshake.spock | mc |
| hour_clock.spock | hc |
| asynch_interface.spock | three_data |
| tcommit.spock | three_rms |

Any change to these inputs, statements or policy requires fresh review.
The approval excludes /1, parsing, export, installation, CLI behavior,
search, other models and general driver activation.

## Reproduce on a guarded build host

Use the following recipes in `formal/experimental/f0` in order. Supply
absolute paths, a new private OUT under /private/tmp, the fleet Cargo
guard and its debug target directory, the Lean lane script and the actual
Lean executable for the reviewed toolchain.

1. `just proof-installed-export OUT CARGO_GUARD DEBUG` builds ast_dump.
2. `just proof-installed-stage OUT LANE LEAN OUT/ast_dump` builds the
   dependencies from a Git archive of the exact approved commit and
   seals the checker under OUT/install/proof-source.
3. `just proof-installed-build OUT CARGO_GUARD DEBUG` builds the default
   CLI separately and embeds the manifest SHA-256 into the opt-in
   `experimental-proof-source-installed` binary at OUT/install/spock.
4. `just proof-installed-check OUT EVIDENCE` uses a new evidence directory
   outside the checkout. It checks default CLI isolation, four fresh receipts,
   both audited roots per receipt, malformed and substituted packets,
   altered policy and manifest, and the weak preservation control.

The experimental interface is
`spock proof-source FILE --model MODEL --out NEW_DIR [--packet PATH]`.
It needs the adjacent checker directory and the pinned host tools. A
feature build without a seal refuses issuance. The trusted local builder,
host, libraries, Lean toolchain, exporter, guards and private working
directories remain operational assumptions. The seal identifies a local
installation and can vary across builds. It conveys no human approval.

Every invocation checks exact source bytes and a fresh export, then
compiles the proposal (or reads an external packet), admission and kernel
in a fresh workspace. It captures the packet again before verification.
Both reads must match the reviewed digest. Only after both theorem audits
pass does it publish verified.json without overwriting existing output.
The packet contains only graph, model, tag and binding. There is no
search trace or search issuer. Exit 0 means verified, 1 means refusal
during checking, and 2 means unresolved for the dedicated weak input
after the preservation control succeeds. That fixture has no authorized
packet digest. Argument parsing can also return 2 without a verdict.
