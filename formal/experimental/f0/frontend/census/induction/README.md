# Canonical symbolic induction

This is the induction input for the next combined census. The preceding
[unified census](../unified/unified.tsv) fixes the cohort and expected
metadata. It supplies no proof. All 166 graph hashes are checked against
the corpus manifest. The scan visits all 294 identities and the report
retains the 84 previously loaded ones.

Use absolute paths and stock Lean 4.37.0. Start with the output of
`just cold` in `../integrated`. Here, run `just build OUT INTEGRATED LEAN`
with a fresh OUT, then `just prove OUT LEAN`. The build refreshes the
loader, canonical interface, dispatch extraction and controls. The second
recipe writes `induction.tsv`, one Lean file per selected candidate, and
`InspectInduction.log` with per-theorem dependency inventories in OUT.
Timings are Lean `#time` milliseconds for the safety proof after binding.

| Outcome | Identities |
|---|---:|
| Full safety | 5 |
| Projected state safety | 18 |
| Unresolved induction | 1 |
| No extraction | 58 |
| Canonical match admission refused | 2 |

For each successful read, the harness compares start count and all ordered
exclusions, including pending refinements. Each proof binds the exact
canonical context, including every start, to the graph, model and coverage.
The reader has already rendered match arms into ordered conditional tests.
The dispatch extractor consumes that chain, and its bridge checks the
actual step and predicate equations. The audit requires the canonical
binding and rejects dependencies on the frozen loader or V2 graph lowering.

[CanonicalInduction](CanonicalInduction.lean) lifts the existing
`TupleProof.ContextSafe` proof with `F0.Canonical.preserveSafe`.
The Wave 4 adapter in generic relied on definitional equality of
diagnoses. The current recipe uses the explicit preservation theorem
and leaves the generic engine sources untouched. Search constants and
proposal modules are forbidden in the proof closure.

All 23 prior proofs survived (16 dispatch, six tuple, one map). Of the
18 projected proofs, 17 exclude step, temporal or fairness settings and
`stock_ledger::conserved` excludes only `inductive@6`. No other requested
property is certified. The arithmetic tactic could not close
`stock_ledger::lost_unit`. A failed tactic provides no trace.

The layout diagnostic runs only after extraction declines. Of 58 such
contexts, 52 lack all three layouts, five delivery models have a scalar
column but use guarded random choices, and `die_hard::die_hard` has a
tuple layout but no extracted program. The two match refusals are
`barriers::six` and `lock_hs::two_procs`. Their zero canonical start count
means no context was returned. Their exclusions come from the prior
cohort and include unresolved refinement requests.
