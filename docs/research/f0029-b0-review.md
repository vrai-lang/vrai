# B0 source receipt, unsigned review candidate

This packet accompanies [F0029](../F0029-evidence-producing-elaboration.md)
and #605. The existing #577 review covers different statements. The
candidate grants no authority to activate the experimental installation.

## What to review

1. Read [Certifies](../../formal/experimental/f0029/B0V1Statement.lean)
   first. Ordinary checker acceptance is an explicit fact about the input.
   The translation theorem assumes it. No result here makes the ordinary
   checker complete. Check eligibility, bounds, ordered declaration and
   occurrence sites, physical slots, deadlock policy, closure and the
   priority of a named failure against the independently loaded frame.
2. [Run.verified](../../formal/experimental/f0029/RustSearchVerify.lean)
   has an unconditional `CheckedPacket contract` conclusion for this
   decoded packet. It includes structural production, lowering and row
   evidence. Its statement reaches 140 project modules, including
   `B0Evidence`, `B0Schedule`, `Pipeline.Layout` and
   `Pipeline.Surface.SeqOps`. Review the purpose of those dependencies
   explicitly. A clean translator exclusion alone cannot settle #577.
3. [Run.sourceReading](../../formal/experimental/f0029/B0V1Reading.lean)
   uses the gate to exhibit the actual projected rows, a versioned
   certificate, continuation eligibility, independent frame agreement and
   the source verdict. This downstream statement reaches 40 project
   modules, with no Pipeline module or structural derivation premise.
   The two generic source and agreement projections each reach 29.
   The downstream theorem has no receipt writer.
4. [The statement walk](../../formal/experimental/f0029/B0V1Review.lean)
   skips library internals and proof terms. It follows definitions, theorem
   types, inductive families and recursor rules. The separate installed
   [dependency walk](../../formal/experimental/f0029/B0V1Inventory.lean)
   includes libraries and proof terms. It bans both legacy namespaces in
   constants, owners and compiled imports. The exact-copy control catches
   the specified renamed body only. Inspect the implementation independently
   for semantic copies and remaining trust assumptions.

The `b0-v1-review` recipe in [b3.just](../../formal/experimental/f0029/b3.just)
checks both captured inventories against [nine pending entries](../../ci/experimental/f0029/b0-review.json).
Each entry lists exact owners and pins the sorted declaration-name and
owner pairs. These hashes detect changes to membership. They do not freeze
definition bodies. The installation source pins and candidate commit bind
the code under review. Controls reject added dependencies, a proof premise,
a missing endpoint, an empty pending set and premature activation. Independent
review must decide the permitted modules and recheck the report boundary.
This candidate does not change #520 or sign any claim.

## Paired experiment

The `b0-v1-compare` recipe checks the original invocation, identical packet
bytes and identical proposed and verified responses across the two profiles.
One local run per outcome used the same guarded stock compiler and previously
compiled, byte-matched shared sources. Time sums guarded verification
processes, including selection and dependency checks for the source profile.
Memory is the largest single process peak. Exclude the search, setup,
compilation of shared modules and local guard relay. Sizes cover the compact
claim only. The CLI's parsed versioned claim is re-encoded using the writer's
separators. The original recording profile emits a schema 1 claim directly.

| Outcome | Profile | Seconds | Peak bytes | Claim bytes |
|---|---|---:|---:|---:|
| Closure | Source | 10.536 | 1,521,090,560 | 273 |
| Closure | Recording | 23.915 | 1,675,411,456 | 243 |
| Violation | Source | 10.303 | 1,509,457,920 | 327 |
| Violation | Recording | 22.309 | 1,686,536,192 | 297 |

The verified responses occupy 132 and 186 bytes respectively under either
profile. The extra 30 bytes in the versioned claim identify the issuer.
These two measurements cannot predict corpus performance.

The `b0-v1-trials` recipe stages and checks 29 mutations. Preserve the
first diagnostic and the compiler status. Legacy evaluation can write a
temporary rendering during error recovery on a crossed packet. The driver
must reject the failed compilation before using any rendering. Separate
CLI tests require the original engine observation, no claim and no retry.

Trust still includes source capture and hashing, the parser and exporter,
executed-IR custody, installation and tool pins, the Lean kernel and its
standard axioms, compiled quotation and JSON rendering, and the process
and file boundary in the driver. A kernel equality about quoted values
alone cannot establish file custody. The old translator remains a
differential reference for B0 and an issuer outside that grammar.

## Freeze and independent custody

Keep the candidate commit, its complete source tree, the guarded compiler
and the isolated installation fixed for a round. Before releasing any
inputs, the independent operator runs `b0-v1-freeze` from the same recipe
file and seals its JSON alongside the commit, build transcript and tool
digests. It verifies both checker manifests and source pins, including the
installed selection plans, and records the proof libraries, exporter, CLI
and unsigned policy. Keep each installation at its original location.
Absolute tool paths are part of its seal. A clean rebuild gets a new seal.

Follow #556 custody. A different model family prepares the sealed programs
and expected outcomes independently. Development lanes receive neither.
Commit to the ordered set, expected outcomes, grammar, budget, compiler,
selection and comparison procedure before any attempt. Use the experimental
strict CLI once per identity without overrides. Keep every refusal,
exhaustion, failed proof and missing result. No retry, substitution,
case-specific proof or adjustment to the freeze is allowed in that round.
The custodian retains raw inputs, exact packets, engine reports, requests,
traces, both proof directories, compiler logs, inventories and costs. Check
the sealed expectations independently. Compare the recording statement on
the very same packet in a separate reference installation. Its output can
never replace a failed source claim. Only the custodian reports results.

For the separate corpus comparison, enumerate eligibility before checking
outcomes. Record the census revision, original total, exclusions by reason,
ordinary checker failures and limits. Freeze the complete eligible identity
list, including repeated selections under different bindings. Preserve
relative entry names and use each requested model, bindings digest, sources
digest, graph digest and settings digest. The JSON input to `b0-v1-cohort`
contains the objects `freeze` and `eligible`, using those six fields from
the requested identity for each list element. Supply its precommitted digest
and the directory of unmodified CLI reports in zero-based census order
(`0.json`, `1.json`, etc.). Archive the two proof directories under
`proofs` and `reference`, keyed by the packet digest. Keep the original
schema 1 reply as `legacy-claim.json` in the latter.

The comparison checks the frozen installation, exact identity, packet
bytes, source dependency records, verified responses, version and outcomes.
It reads retained evidence. It cannot establish census completeness,
independent custody or kernel acceptance on its own. Check the guard logs
and independently rebuild the proofs. Report zero eligible identities as
zero. No fixture or empty corpus can satisfy the independent challenge.
Activation and further language work remain gated by #605.
