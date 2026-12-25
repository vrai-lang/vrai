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
| Full safety | 6 |
| Projected state safety | 19 |
| Unresolved induction | 1 |
| No extraction | 56 |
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
diagnoses. The original three strategies use the explicit preservation theorem.
The new rules use `F0.Canonical.inductionSafe` directly. Search constants and
proposal modules are forbidden in the proof closure.

All 23 prior proofs survived (16 dispatch, six tuple, one map). Of the
19 projected proofs, 18 exclude step, temporal or fairness settings and
`stock_ledger::conserved` excludes only `inductive@6`. No other requested
property is certified. The arithmetic tactic could not close
`stock_ledger::lost_unit`. A failed tactic provides no trace.

The layout diagnostic runs only after extraction declines. Of 56 such
contexts, 50 lack all three layouts, five delivery models have a scalar
column but use guarded random choices, and `die_hard::die_hard` has a
tuple layout but no extracted program. The two match refusals are
`barriers::six` and `lock_hs::two_procs`. Their zero canonical start count
means no context was returned. Their exclusions come from the prior
cohort and include unresolved refinement requests.

## Wave 6 symbolic rules

The two new rules check open equations for the entire ordered source step
and safety checks. Layout extraction only proposes parameters. The kernel
checks the source equations at arbitrary rows, including raw faults before
deduplication. Both proofs show that a successor exists. Neither constructs
a reachable state set. The audit rejects finite closure, search, alternate
reader and legacy translation dependencies.

| Root | Input | Scope | Prior finite result |
|---|---|---|---|
| `Proof254.safe` | simple / five | Full | 512-state witness limit |
| `Proof234.safe` | real_time_hour_clock / mc | Projected | 216-state replay timed out |
| `ScaleEight.safe` | scratch copy of simple with N = 8 | Full | outside census |

* **Scatter** represents two binary maps and a three-phase enum map as
  functions. The candidate uses a ring predecessor. The proof works for
  any in-domain read route. Publishing and gathering each change two cells
  simultaneously. If a gather finishes the final index, its source was
  either that index in the published phase or a finished index. In both
  cases the copied value is one, witnessing the existential. The bridge
  checks both quantified requests, the generated range check through the
  canonical bounded-key fallback, and the terminal stutter.
* **Timer** handles a cyclic bounded field, monotonic bounded time and a
  signed elapsed counter. It validates the product of starts (72 here)
  and symbolic reset and advance equations. The cap and horizon bound
  checked arithmetic, and choosing unchanged time supplies a successor.
  The result covers generated bounds, fault and deadlock checks only.
  The excluded temporal property at `properties@6` remains unchecked.

These are specialized induction schemas. They do not handle arbitrary
map programs, sets of register values or arbitrary clock actions. They
add two distinct corpus safety results beyond the Wave 5 finite limits.
The experimental CLI would need strategy selection and replay support
before it could use these new rules. No driver or contract change is implied.

### Controls and profiling

Run `just scale OUT LEAN DUMP` once after the build with an absolute path
to the surface AST exporter. It changes only scratch copies. The larger
instance retains the source model name `five`. Replacing the publication
conjunct with true must leave the request equation unresolved. Writing
zero must leave the action equation unresolved. The test requires those
specific failures and no proof objects. A separate kernel check confirms
that the first edge of the latter mutant reaches false predicate slot 2
from a clean start. A refusal alone implies no violation.

After proving the cohort, `just profile OUT LEAN` compares the same
generated handshake theorem against the Wave 5 adapter and this one,
with the same library and warm dependencies. It records process wall
and CPU times, Lean profiling and theorem times in OUT/profile. This
measures proof replay only. It excludes the CLI proposal and packaging.
The tuple tactic now reduces the closed hint once before applying the
bridge and arithmetic lemmas. The kernel checks both against the literal
program. New jobs import only the proof family they use.
