# Experimental portable family report

[#520](https://github.com/vrai-lang/vrai/issues/520) asks whether a
reader can check a verdict without trusting its producer. The first
target is the [M8.2](f0029-production-receipt.md) publish proof. The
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

## Wire boundary with #582

The portable artifact has its own schema, `vrai.portable-family/1`.
It is a separate deterministic projection of an exit-0 `certified`
report with status `safe`, policy `proof_only` and production evidence
`vrai.production-elab-safe/2`. It leaves the original receipt, candidate
and invocation-bound settings untouched. The portable settings describe
the mathematical request without installation paths or a run nonce.

This follows [the outcome contract at f3972bbf7](https://github.com/vrai-lang/vrai/blob/f3972bbf7/docs/research/outcome-contract.md#6-coordination-with-the-production-receipt).
The producer owns the adapter for the outer evidence report version.
The portable verifier consumes neither v2 nor v3 of that outer report.
An exit-1 violation needs a separate replay proof. Exit 15
(`unsupported`, `load_failure`, `inconclusive`) and exit 150
(`evidence_failure`) never earn this artifact. A failed portable
verification is an evidence failure and earns no model verdict.

## Publish wire format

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
directory and stages the verifier, `publish.spock` and
[`publish.json`](../../formal/experimental/f0029/portable/examples/publish.json).
The example is the 12,054-byte projection of the M8.2 host acceptance
capture at `60f366d42`. The reader has no dependency on the example
file or its digest. It treats the supplied report as untrusted data.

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
Its test module does not ship in the verifier.

Render `recheck` with the absolute lane runner, verifier directory,
source, report and two absent absolute work directories under
`/private/tmp`. Run the rendered script outside just. The required
host monitor wraps each stock Lean process. The input phase emits
no verdict. Only successful reconstruction of the endpoints and the
subject check can establish safety. The split `bootstrap` and `finish`
recipes are for continuing a single controlled build. Never accept
someone else's compiled base as an input to a clean recheck.

## Statement boundary with #577

The publish roots in `F0029.Induction.Run` are `checkedExport` and
`checkedPublish`. The literal statement uses `raw`. The quantified
statement uses `graphAt` and has only the positivity premise. The
verifier fixes these types and names. The [statement audit](https://github.com/vrai-lang/vrai/issues/577)
must cover the expected types and the definitions they reach, including
the graph and label construction. A proof-side premise cannot grant
itself admission by appearing in the report. Separately, check proof
dependencies transitively against the stock axiom allowance of
`propext`, `Classical.choice` and `Quot.sound`. A statement hash alone
establishes neither check.
