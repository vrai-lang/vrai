# Experimental fair refinement under constraints

This checks [one draft claim](WithinRank.lean) with `--experimental-within-rank`.
It certifies every requested map together. It produces no driver result or ledger
entry and leaves model temporal properties alone.

Run `just prove LIB OUT SPOCK DUMP ENTRY MODEL` with the same paths as
[the unconstrained replay](../v11_fair_rank/README.md). `just controls LIB OUT SPOCK DUMP`
also tries excluded starts and steps, a blocked helper and an unfair stutter.

## Which steps count

* Safety uses **raw** starts and every raw step from within the constraints.
  A step that exits still has to map to a spec step or leave the image unchanged.
* Every admitted reachable state must have a fair continuation **inside** the
  constraints. The existing [confined semantics](../v11_confined/V11Confined.lean)
  includes stutters. A fair action whose only changing successor is excluded
  can still be enabled. Filtering the action before deciding enabledness would
  let an unfair stutter stand in for a continuation.
* The same ranking rules as for unconstrained refinement apply to **admitted**
  steps and to stutters. Both sides evaluate fairness on raw action results.
  The checker requires the model's actions, the image and the spec's actions to
  answer at every admitted reachable state.

The source reader reuses the v1.1 loader, map and fairness expansion. It refuses
symmetry, vacant clauses, unsupported requests or a missing constraint. Spock checks
the source independently. The untrusted proposer searches within the CLI search
budget, using the existing confined continuation and temporal solvers. Lean checks
the results against the exported parser graph. It does not verify the parser.
A failure, including an exhausted budget, provides no proof.

The intended consumer is the finite route of the source driver, subject to
review of the constrained claim. The older claim continues to leave these
requests open.
