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
