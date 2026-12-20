# Two-author round preregistration draft

This draft records custody and the production rehearsal. The grammar,
limits, submission rules and final fingerprints await completion and
independent review. No development rehearsal is a sealed challenge run.

## First-run custody

The coordinator alone holds both submissions. Before disclosure or execution,
retain the original safe source, mutant and explanation digests for each
author independently of the files. Bind each one-shot capture directory
to its own reviewed manifest in a separate private directory. Record the
manifest fingerprints independently before running either trial.

For each author, retain the first-run capture SHA-256 **from the live trial
output** in the coordinator's independent record before scoring or transferring
the bundle. Supply this recorded digest to the scorer. Never substitute a
digest from the bundle or a later recomputation. A replacement bundle with
recomputed receipt and capture hashes can be internally consistent. Missing
or mismatched independent evidence precludes a pass. Preserve failed and
interrupted first results without a retry.

## Development rehearsal

From a clean checkout, `scorer-test` in the challenge justfile takes the
accepted drivers and paired-results directories. It exercises `freeze`,
`verify` and `score` on the production installation with retained public
barrier and mutant records. Only the outer development capture is assembled
anew, in a temporary directory. It checks both reconstructed packets byte
for byte and rejects a relocated manifest and a wrong capture seal.

The manifest hashes installed objects and source files separately. It maps
the certified-run and Certificate273 libraries to their project directories.
The #577 statement audit comes from `15262f66e`. The shared module cache
also includes `FamilyGuardOutcomes`, whose last source before removal is
available at `71d889896`. Both historical source keys include the full Git
revision and their contents must match the pinned SHA-256. This inventory
records binary identity and source references without claiming a rebuild.
