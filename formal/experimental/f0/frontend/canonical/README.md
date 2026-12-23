# Experimental canonical source semantics

`F0.Canonical.read g m` is the single graph-to-context entry point for
finite replay and induction. It validates the graph identity, links and
composes the selection, resolves obligations and constructs one frame.
After constant evaluation and bound specialization, it applies
`SemSystemV2.dispatch` to state method tails and immediate quantified
tails, including the selected init, next and request bodies. Assumptions
and initialization then use the resulting context. Rejected dispatch
ends the attempt. There is no retry against a different graph or loader.

## Engine inputs

Import `CanonicalEngines` and use the successful context's `ctx` and
ordered `starts`. The following statements share `F0.Canonical.Safe` and
`F0.Canonical.Violation` on the original graph, model and coverage.

* Induction uses `inductionSafe` with a `Bound g m scope c` proof,
  invariant, initial cases, preservation and clean diagnostics.
* Finite replay uses `finiteSafe` with `check g m scope (closure states)`
  or `finiteViolation` with `check g m scope (trace tr f)`. The checker
  rederives the context from the original graph. Proposals carry no
  authority to choose a context or change the scope.

`Bound` requires the exact read equation and coverage equality.
`identity` recovers `c.plan.source = g` and `c.model = m`. The plan retains
the composed graph in `canonical`, original effective settings and their
positions in `view.metadata`, and resolved refinement requests in
`pending`. Coverage is full only when both exclusions and pending
refinements are empty. Projected coverage includes every omitted key
and entry position, plus each refinement's position, target and mapping.
The goal concerns state safety under the selected deadlock policy.
No proof of excluded properties or pending refinements follows.

The old loader entry point remains available to reproduce the Wave 3
census. The canonical reader shares its initialization implementation
and supplies checked elaboration before any start is computed. Only
the compatibility proof imports the prior graph semantics as a premise
for comparing results. The audit excludes the frozen graph reader,
V2 graph lowering, the old loading entry point and search from the
canonical read and PCR proof dependency closures.

## CP2 and CP4 evidence

Run `just check OUT LANE LEAN DUMP` here with a fresh absolute output
directory under `/private/tmp`, the lane guard, Lean 4.37 and the surface
AST exporter. The recipe checks the 166 source/export pairs, replays the
294-row expanded scan and generates closed jobs on the original quoted
inputs. Read `OUT/src/contexts.tsv` for the theorem names and exact
exclusions. Graph export, decoding and quotation remain input custody
assumptions. The interpreter scan supplies observations only.

* All 50 prior selections have a kernel proof of `Compatible`. The
  equality premise reduces by reflexivity on the entire prior V2 context
  and ordered starts. The theorem transports safety in both directions,
  every trace and failure, and observations and diagnoses on every state.
* 32 additional selections have kernel proofs of `Initialized`. In
  total 82 contexts (23 full and 59 projected) have 284 starts. Seven
  refinement requests remain attached. Initialization alone establishes
  no safety verdict.
* For `pcr_stages::five`, `PCR.verified` checks a literal 83-state closure.
  It retains fairness at 6, properties at 8 and the refinement at 9
  targeting `pcr_clean::main` via `State::as_clean`. Truncating the
  closure, claiming full coverage, shifting an exclusion or removing
  the refinement fails.
* The two remaining selections have kernel proofs of match refusal.
  In `spock/specs/barriers.spock::six`, `step` dispatches but
  `as_barrier_pc` (lines 116–121) uses grouped alternatives outside
  the scalar key grammar. Its refinement to `barrier::main` remains open.
  In `spock/specs/lock_hs.spock::two_procs`, `step` and `stutters`
  (lines 37 and 69) inspect a variant with a named payload. The scalar
  planner rejects that domain. Both refinements to `lock::main` and
  `peterson::main` remain open.

The existing engine callers, signed inventories, driver and contracts
are unchanged. Adoption requires independent review and the future
dependency audit and human sign-off for the selected statement.
