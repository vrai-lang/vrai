# Signed #577 reading for vrai.tcommit-source/1

Josh Vera approved the statement at
`e890ad778f0d0f4913107b77cbffb322f897fe8d` only. Approval covers the
unchanged `tcommit.spock::three_rms` graph, 34 states, 93 ordered emissions,
the 20 statement modules below, zero legacy constants and imports, and
standard axioms only. Changes to this boundary require fresh human review.
The installed driver is separately reviewable.

The opt-in [unified installation](../README.md#f0029-unified-experimental-installation)
requires the exact revision in `active.json`. Rust reserves the issuer
before lowering and never retries recording. Only an audited proposal
whose statement and proof inventories match the reviewed pins can produce
a claim. The earlier isolated prototype still uses `policy.json`.

## Statement for review

Read [Certifies](TCommitStatement.lean) at
`F0029.RustSearch.Run.verified`. There are no premises. The subject is
the exact unchanged single-file `tcommit.spock` graph, model `three_rms`,
with one written `State::consistent` request. Initialization and type checks
are mandatory. Deadlock checking is disabled in both readings. An empty
successor list can therefore be safe.

The observed packet is a successful, complete closure with 34 distinct
projected states. Source evaluation and the executed IR give the same
93 ordered emissions before deduplication. At the simultaneous row each
of the three keys has both alternatives in order. The source closure
covers every reachable state. The theorem concludes `SourceSem.Safe`.
It makes no liveness, deadlock freedom or general compiler claim.

## Signed statement allowlist

[TCommitAudit](TCommitAudit.lean) walks the theorem type, definitions,
constructors, mutual inductives and recursor rules. It follows other
theorems through their types. The exact sorted project module set is

- `CertifiedRun.Order`, `CertifiedRun.Transport`, `Composed.Act`
- `RustSearchRows`, `RustSearchTransport`, `RustSearchValidation`, `RustSearchVerify`
- `ScopeIdentity`
- `SemEval`, `SemFrame`, `SemObservation`, `SemSystem`, `SemValue`, `SemVerdict`
- `SpockIR.Eval`, `SpockIR.Syntax`, `SpockIR.Value`, `Surface.Syntax`
- `TCommitData`, `TCommitStatement`

Init, Std and Lean are excluded only from this statement walk.
The independent proof inventory traverses compiled proof bodies too.
It forbids Pipeline.Surface.Tr and Pipeline.Surface.Verify constants
and imports. Allowed axioms are propext, Classical.choice and Quot.sound.
A proof-side premise must fail both the endpoint form and the module
test. The private policy permits only the single pending root and no active roots.

## Reproduce the isolated prototype

From the parent directory use `just tcommit-issuer LEAN CHECKER RAW SEAL OUT`
with absolute paths. LEAN is the matching Lean 4.37 executable, CHECKER
the shared object directory's parent, SEAL its independently retained
manifest SHA-256, RAW an unsealed `quantified-build` binary directory
containing spock and surface_ast_dump, and OUT a fresh private path.
No installed verifier is called.

The private parent requests strict scope and packages a checker-free /1
payload and ordered emissions in a separate contract envelope. The options
in that payload describe the parent request. The actual VM argv, settings,
nonce and transcript digests are retained in parent.json. Each run uses
a fresh differential replay and a separate unsealed VM child. The source
pin, exporter, observation, site numbering, JSON decoding, quotation,
compiler objects and byte custody remain trusted.

Read a/ and b/ under OUT. The Lean gate rereads the input. Only after both
audits, the refusal controls, and final packet and policy checks does the
parent publish private verified.json answers. They carry the draft tag,
input digest and run identity. They are not installed receipts.
Review the exact modules in statement.json and the transitive closure in
issuance-constants.json and issuance-imports.json.
