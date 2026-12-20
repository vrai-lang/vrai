# Experimental portable family report

[#520](https://github.com/vrai-lang/vrai/issues/520) asks whether a
reader can check a verdict without trusting its producer. This
experiment covers the three [M8.2](f0029-production-receipt.md) families. The
reader supplies a separately obtained verifier, stock Lean 4.37.0, the
source file and the report. The producer supplies no executable code,
module search paths, libraries or compiled proofs.

## Claim and trust

The reader checks the literal production `ElabSafe` statement for the
reviewed graph and the corresponding theorem for every positive size
of the specified carrier. It checks one selected model and its entire
ordered inventory, including generated predicates and deadlock policy.
It makes no claim about the identity of a historical process, what a
particular binary executed, elapsed time or cache freshness.

The verifier owns the reviewed source and Surface graph digests, model,
settings, proof sources, endpoints and dependency policy. The report
can select none of them. A reviewed source–graph pair remains a trust
assumption. Checking both digests does not prove that a parser produced
the right graph. General correspondence under #273 remains open, so
this experiment does not close #520.

After elaboration the verifier reads the source and report again,
decodes only the reviewed export and compares its quoted graph and
selected model structurally with the compiled definition of `raw`.
It checks the staged inputs and the reconstructed subject separately.
The reconstructed theorem `portableAnchor` ties the anchor size to
that literal graph, model and carrier. All three families require
initialization and type checks.

| Source | Model | Carrier | Anchor | Invariant | Generated | Deadlock check | Every-size endpoint |
| --- | --- | --- | ---: | --- | --- | --- | --- |
| publish | workers | Worker | 2 | State::recorded | none | yes | checkedPublish |
| tcommit | three_rms | RM | 3 | State::consistent | none | no | checkedCommit |
| bounded_publish | workers | Worker | 2 | State::recorded | (declared types) | yes | checkedBounded |

## Wire boundary with #582

The portable artifact has its own schema, `vrai.portable-family/1`.
It is a separate deterministic projection of an exit-0 `certified`
report with status `safe`, policy `proof_only` and production evidence
`vrai.production-elab-safe/2`. It leaves the original receipt, candidate
and invocation-bound settings untouched. The portable settings describe
the mathematical request without installation paths or a run nonce.

Following [the revised outcome contract at 61e016bd6](https://github.com/vrai-lang/vrai/blob/61e016bd6/docs/research/outcome-contract.md#35-report-schema-version),
the sender requires `vrai.evidence-report/2` for parametric certification.
Version 3 is reserved for `finite_only`. Relabeling the report or
adding a typed stop fails. The sender checks the selected model, attempt
and verification phases with the M8 reader, checks the ordered ledgers,
and reconstructs the production binding from the reviewed family and
source. It checks the full canonical request, including the exact Rust
certification assumptions, empty model assumption and induction lists,
limits and ordered invariant identity. Each reviewed family has one
invariant. Its file and byte offsets come from the matching method
declaration in the pinned Surface export. The packet and production
binding require exact fields, including a well-formed Lean digest,
even for fields omitted from the projection.
This checks consistency only. It cannot authenticate historical
tool bytes, timings or the original host's settings. The portable reader
receives none of those fields and consumes neither outer report version.
An exit-1 violation needs a separate replay proof. Exit 15
(`unsupported`, `load_failure`, `inconclusive`) and exit 150
(`evidence_failure`) never earn this artifact. A failed portable
verification is an evidence failure and earns no model verdict.

## Family wire format

The report is one compact UTF-8 JSON object, sorted keys and no trailing
newline. It contains exactly `claim`, `seal` and `surface`. The seal is
lowercase SHA-256 of the canonical claim bytes. The claim includes the
SHA-256 of the full canonical Surface bytes. It also carries the entry,
source and source-graph digests, policy, strategy, limits, ordered
requests with sites, mandatory obligations, generated predicates,
subject, toolchain, template map and checker pins, trust list, axiom
allowance and the two statement texts with UTF-8 SHA-256 digests.
`cached=false` requires a fresh proof. Reusing this deterministic
artifact makes no assertion of a fresh invocation.

The Lean reader constructs the complete expected claim and seal from
its policy and the independently supplied source. It compares the
envelope byte for byte and checks the remaining graph bytes against
the reviewed export pin before decoding. This rejects duplicate keys
and ignores no extra fields. Each external file is limited to 64 KiB.
The current statement hashes identify the displayed types. The
definition-closure audit under #577 is a separate obligation.

## Experimental recipes

Use the [portable justfile](../../formal/experimental/f0029/portable/justfile).
For a checkout with no prior installation, `demo` takes an absent
directory and the family name (default `publish`). It stages the
verifier, source and corresponding [portable example](../../formal/experimental/f0029/portable/examples)
for testing the reader. The original examples came from M8.2 host
acceptance at `60f366d42`. For the [#587 repair](f0029-production-receipt.md#587-template-revalidation)
the reader fixtures change only the template digest and the claim seal.
They exercise independent reconstruction. To check issuance, `issue-test`
requires the projection of a fresh installed report and packet to match
the example byte for byte. The reader itself treats any supplied report
as untrusted data.

On the producer, `issue` takes an M8 replay directory containing
`report.json` and `packet.json` and a new output file. `issue-test`
checks the producer against that capture and the example. Separately, a verifier
distributor runs `package` on the trusted checkout with an absent
output directory. Neither Python program is part of the reader.

The reader checks an ordered SHA-256 manifest of the shared Lean
sources against a constant in `PortableBase` before compiling them.
Before compiling the graph-dependent modules, the reader hashes the
staged Lean sources under the same logical names used in M8.2. It
compares the resulting template map and the separate endpoint checker
against its own pins. The `input-test` gate checks imports-only copies,
malformed inputs and resealed mutations in a separate scratch directory.
It substitutes the other two genuine reports, sources, exports and
resealed pairs for each family, covering all six directions.
The `cross-test` gate includes `input-test` and takes an additional
M8.2 `bounded_publish/packet.json` as test data. It validates the
bounded export against the reviewed pin before substituting the
source, export and resealed pair for publish. No test module or M8
packet ships in the verifier.

Render `recheck` with the absolute lane runner, verifier directory,
source, report and two absent absolute work directories under
`/private/tmp`. Run the rendered script outside just. The required
host monitor wraps each stock Lean process. The input phase emits
no verdict. Success requires the reconstructed subject, both endpoint
statements and kernel replay. The split `bootstrap` and `finish`
recipes are for continuing a single controlled build. Never accept
someone else's compiled base as an input to a clean recheck.

## Detached reproduction

In a clean checkout use the portable justfile's `cohort` recipe with
the host runner and an absent absolute output directory under
`/private/tmp`. An optional third argument is the M8.2 acceptance
directory for sender and original packet tests. The reader works
without that directory. Run the generated `gate.sh` outside just,
then give the output directory to `costs`. The gate shares a single
new base build across three private proof directories. Tests run in
separate directories and contribute no modules to verification.

Only the trusted verifier, one source file and one report cross into
the reader. The distribution contains Lean source, inventories and
`stage.sh`, emitted by the distributor's recipe. The staging script
runs with an empty environment except for an unusable search path.
It uses Bash and absolute paths to standard file utilities. Its
`base.plan`, `input.plan` and `proof.plan` contain one stock Lean
argument vector per line. All module names come from the verifier.
Run in that order, stopping on the first failure. The first two plans
use only their respective fresh directory as the project search path.
The last uses the proof directory followed by the new base directory.

The fleet host runs each vector through its required external Python
monitor. Stock Lean runs with networking and child processes denied.
The verifier uses no Python, Spock, installation, package manager,
network access or precompiled project modules. This demonstrates a
clean project build on the supervised host. It does not establish
that Python is absent from the host OS.

## Cold reconstruction measurements

On the fleet Mac with stock Lean 4.37.0, the verifier at `3ca07d40a`
built 278 shared modules plus the digest and base checks in 525.04 s,
peaking at 1,431,470,080 bytes. The separately staged base matched
every source byte and the order of the detached checkout's plan.
The same run used that fresh base for all three proofs. No prior
project build, installation or Spock process supplied a module.

| Family | Report bytes | Verifier bytes | Family phase (s) | Final check (s) | Cold total (s) | Peak RSS (bytes) | Replayed declarations |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| publish | 12,054 | 4,221,046 | 102.70 | 29.35 | 627.73 | 4,296,687,616 | 8,390 |
| tcommit | 20,286 | 4,226,976 | 127.81 | 40.32 | 652.84 | 4,301,930,496 | 8,663 |
| bounded_publish | 11,465 | 4,226,084 | 104.35 | 29.51 | 629.39 | 4,295,983,104 | 8,398 |

The `costs` recipe sums the monitor's per-process wall times and
takes the largest single-process resident set. Each cold total charges
the entire shared build once, before rounding. Independent work could
overlap. These are reconstruction costs excluding queue time, staging,
monitor startup and negative tests. The family phase includes input
checks, proof construction and the final `Verify` module, which loads
the target, audits statements and replays the proofs. Verifier bytes
include inventories and staging code. Report and source are separate.

| Family | New reader policy lines | Existing exclusive M8 proof lines | Family phase Lean processes |
| --- | ---: | ---: | ---: |
| publish | 43 | 136 | 51 |
| tcommit | 42 | 936 | 46 |
| bounded_publish | 43 | 266 | 51 |

Policy lines count both `ReviewedInput` and `ReviewedEndpoints`,
including imports and blank lines. The sender also registers one
endpoint per family and reuses the existing M8 family table. The
exclusive counts use module name and file bytes to exclude proof
inputs shared by two or more families. They are existing proof costs,
separate from the marginal reader policy.

The three rechecks emitted 296 standard axiom reports including the
shared build. Fifteen existing shared modules emitted linter or
deprecation warnings. All family leaves passed with warnings treated
as errors. Each family rejected 44 input controls and 17 audit or
graph controls. Publish also rejected the four original bounded packet
substitutions. The separate sender suite now rejects 58 mutations per
family, including 15 resealed nested request and attempt mutations.
These experimental checks cover the three reviewed pairs. General
source translation remains outside the guarantee.

## Statement boundary with #577

The roots in `F0029.Induction.Run` are `checkedExport` and the family
endpoint above. The literal statement uses `raw`. The quantified
statement uses `graphAt` and has only the positivity premise. The
verifier fixes these names and elaborates the two propositions in
`PortableGraph` and `ReviewedEndpoints`. The final verifier imports
Lean and its own audit and input policy. It loads the target in a
second environment and compares the kernel expressions structurally,
without unfolding aliases.

The [candidate policy](../../formal/experimental/f0029/portable/PortableAudit.lean)
for [#577](https://github.com/vrai-lang/vrai/issues/577) follows types,
definitions, opaque bodies, constructors and recursor rules. A theorem
contributes only its type. The allowed declaration sets are frozen
independently of the environment being checked. From the M8.2 endpoints,
`ElabSafe`, `Frontend.tr` and `raw` reach 4,294 project declarations in
48 modules. Adding `graphAt` reaches 4,375 in 51 modules, adding
`ParametricInput`, `DriverInput` and `Frame`. All three families agree.
Each pin hashes a compact JSON array of owner and declaration pairs
sorted by Lean's `Name.lt` on declarations. Names are arrays of text
and numeric components. An extra declaration in an allowed module fails.

**The statement audit alone cannot freeze meaning.** A change to a
definition body can preserve all these names. Independent pins cover
the 278 shared source modules, each family's proof templates and checker,
and the reviewed source and graph bytes used to elaborate `raw`. The
reader itself, including its policy and the stock Lean distribution,
must be obtained independently. This candidate policy carries no human
statement sign-off.

The proof traversal includes theorem bodies for both roots, the anchor,
label count and distinctness, family agreement, reported invariant keys,
`slotAgreement` and the family-specific roots listed in each
`ReviewedInput` policy. Only `propext`, `Classical.choice`
and `Quot.sound` are permitted axioms. The verifier compares every reused
declaration with the trusted environment, then replays all additions
in its kernel. The `audit-test` recipe takes the runner, completed base
and proof directories and an absent scratch directory. It exercises
proof-side aliases, extra premises, a restricted domain and a concealed
axiom behind an unchanged statement. Its deliberately invalid fixtures
are excluded from the verifier distribution.
