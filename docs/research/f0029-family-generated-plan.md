# G4 M6 · a generated range check at every positive size

Propose **36 checkpoints**, with reviews at 12 and 24. The target is a new
experimental fixture, `bounded_publish.workers`, derived from
[publish](../../formal/experimental/f0029/fixtures/publish.spock). Keep the
worker map, two-worker anchor and enabled deadlock check. Replace the set
with `stamp: 0..=1`. Start all workers waiting with stamp 0. A worker may
publish if waiting or the stamp is 1. Write Sent and stamp 1. Request only
`recorded`, meaning every worker is waiting or the stamp is 1. Republishing
remains enabled. Leave both accepted fixtures unchanged.

The literal range exercises [production bound recording](../../formal/Surface/Surface/Check/Expr.lean)
and [typeOkOf](../../formal/Pipeline/Pipeline/Surface/Tr/Model.lean).
Both M5 inputs produce `none`. Here the checker must retain the two bound
expressions, and translation must produce `some` with a real membership test.

## Work and budget

| Checkpoints | Evidence |
|---|---|
| 1–4 | Export the fixture and run the installed family path first. [Record.layout](../../formal/experimental/f0029/RecordGenerator.lean) currently admits only variants and sets after the map. Reuse the existing integer column and closed-range machinery. Confirm the generated check survives into the induction obligations. Coordinate any shared generator edit with its owner. |
| 5–14 | Extend the family field and body proofs for literal bounds, integer reads and writes. At 12 demonstrate both `boundExprs` lookups. Prove production checker success for all positive sizes. |
| 15–22 | Prove exact `trBound`, `tyOk` and `typeOkOf` results. Generalize the [shared assembly](f0029-family-tcommit.md) to carry the optional generated prefix through model, full translation and acceptance. |
| 23–30 | At 24 show the slot mapping on the anchor. Prove ordered initial, successor and predicate results including faults for every input value. Derive production `ElabSafe` through `Frontend.tr` from positivity alone, including the raw anchor. |
| 31–36 | Run controls, rebuild publish and tcommit, measure marginal cost and family-specific obligations, audit axioms and obtain isolated host acceptance and independent review. |

## Acceptance

* Prove the exact list `["(declared types)", "recorded"]` with generated
  slot 0 and requested occurrence 0 at slot 1. Include the generated prefix
  in `inductiveInv`. Check both endpoints, an out-of-range value and a
  malformed state. Reject dropped, reordered and widened checks.
* Change only the initial stamp to 2. All workers still satisfy `recorded`.
  Show the generated check alone fails and the edited model is unsafe.
  Require no family certificate and a checked finite violation at slot 0.
* Match the installed experimental receipt's subject and export to the
  production proof input. Preserve both M5 endpoints with no generated
  prefix. Stop on a semantic discrepancy or repeated stalls. Receipt
  integration, SI-05, F0028, differential checks and human sign-off remain
  separate.
