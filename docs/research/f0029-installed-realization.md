# Experimental installed production verification (#576)

## Checkpoints 1 to 4

The [installed gate](../../formal/experimental/f0029/installed/justfile)
packages two fresh experimental drivers with the same CLI, exporter,
Python interpreter and structural modules. The production installation
adds the shared library dependencies, per-request templates from
`60b8c60a1` and a statement audit. The gate compares the installed
templates and their order with both successful CP24 proof trees. Only
the gate uses those trees. The installed verifier rebuilds proofs from
the ordinary source export in a new private directory.

For an automatic positive atom family request the driver runs the
existing induction strategy. In the production installation, record
induction with deadlock checking, no assumptions and no generated
predicate also requires production realization. This selection is
conservative about the settings and can still encounter an unsupported
expression. If the selected production proof fails, verification fails
without falling back. The smaller installation and other successful
family paths report structural backing.

The proposal names the required endpoint in the receipt-bound artifact.
The verifier recomputes the endpoint and checks the entire artifact.
Only after successful verification does the final `DriverUniversal`
phase report `backing` as `production` or `structural`. That phase sums
the additional guarded wall times and takes the largest RSS. The
observer checks the label against the installation and receipt subject.
The CLI removes verification, evidence and artifact on verifier failure.

### Endpoint policy for review

[ProductionAudit](../../formal/experimental/f0029/installed/ProductionAudit.lean)
uses the #577 checker from `15262f66e`, pinned by revision and SHA-256.
The gate needs this Git object locally. Independent references pin the
unconditional original verdict and the family theorem with just the
size and positivity binders. Only the quoted raw input is spliced.
The policy follows definitions in the two input modules and admits
the production frontend and safety meaning, model selection and the
carrier projections used by resizing. The ledger pins the statement
and definition closure, including the plain-model safety conjunction.
The frontend also contains an opaque IR placement routine, `Tr.retype`.
`safetyProjection` proves by reflexivity that these safety statements
observe only the accepted meaning. The audit checks standard axioms
independently of the statement policy. Exporter fidelity and byte-level
input binding remain outside these theorems.

The gate checks that a proof assuming realization, an anchor substituted
for the family theorem, digest drift and an empty inventory are rejected.
The negative installation is a separate test copy. Its final realization
equality passes through a model with the opposite deadlock policy. The
CLI test requires failure at that proof without any certificate or
verification label. The frozen generator and original evidence stay
unchanged.
