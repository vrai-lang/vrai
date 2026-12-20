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

## Checkpoints 5 to 8

The host `paired` recipe takes the successful `gate` drivers directory
and the sealed lockage source. It rechecks the failed realization's CLI
command, source, installation, output digests and exit 150 diagnostic.
It then checks both installations against the checkout and the gate's
tool pins. The archive reader can still compare old structural captures.
Both live profiles require the endpoint and verifier label.

For lockage and the barrier, each installation runs the ordinary
experimental CLI twice with the model and carrier, leaving strategy
selection automatic. Cold means the first timed invocation for that
input and installation. Warm means the next invocation. Each starts
a fresh process and proof directory. There is no OS cache flush.
All four runs of a family read one private, read-only source at the
same canonical path. Rust hashes the serialized program, including
absolute file names, into the settings digest. Per-run source copies
changed that digest in the first lockage pair at `6c84bc5d0`.
The comparison requires distinct invocation IDs and receipts, identical
exported graphs, settings, limits, ordered requests, mandatory checks
and conclusions, and the expected endpoint for each profile.

The host retains each packet and its timings. `costs.json` records
elapsed CLI time, summed verification phase time and the larger of
the process RSS observation and CLI-reported peak. The log gives the
paired wall time differences and ratios. Installation, independent
receipt reconstruction and subsequent replay controls are outside the
timed interval. Costs alone do not indicate a passing gate.

The production installation must also report the six-state barrier
violation, leave the blocked family progress goal open and report a
three-state deadlock at its anchor. Kernel checks use the resulting
packets to replay both failures, reject a shortened or redirected trace,
check the deadlock predicates and witness disjoint enabled actors on
lockage. These are development regressions. The original challenge
result remains a failure.
