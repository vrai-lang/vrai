# One source safety statement for both engines

Unsigned research draft for #557 and #577. The signature count is constant
in the number of models. Proof size and checking time can grow.

`SourceStatement.lean` defines the proposed statement family

```lean
SourceDraft.Claim graph model scope constraints pending outcome
```

Pin the declaration, reader, semantics and audited import closure once per
language profile. A job binds the original decoded graph and selected name,
then recomputes the selection in Lean. Never accept a caller-supplied
`Reader`, a swapped graph, or an existential over readers. The draft pins
`v2` (prepare, lower, load). Its current domain is the intersection of those
three operations. The expanded loader alone does not grant admission.
The decoded graph is the trust boundary. Source parsing still needs a
separate binding at installation.

* `Full` has no omissions. `Projected first rest` has at least one. Match
  the ordered setting names and zero-based entry positions after linking
  and inheritance. Track each refinement request, target and mapping in
  `pending`, counting its setting occurrence once. A projected result covers
  state safety only. Never infer temporal, fairness, step or refinement
  success, or use `expect` as evidence. `recover_full` derives
  `SemSystemV2.Safe` on the canonical model when omissions are empty.
* Require successful assumptions and all ordered starts from the reader.
  Empty initialization, false or faulting assumptions and semantic gaps
  produce no claim. A violation needs a nonempty legal trace, clean prefix
  and exact final diagnosis. Lean stores the final state first.
* `SafeC []` reduces definitionally to ordinary reachable safety. Today's
  reader refuses constraints. The reserved nonempty case requires a
  surviving start, checks invariants even at filtered boundaries, checks
  state filters before step filters and uses raw successors for deadlock.
  A filter evaluation error cannot establish safety. A boundary-only
  failure without an admitted trace gives no violation claim. A future
  reader must derive every filter from the bound source, preserving order
  and occurrences. This keeps the statement schema stable. Review the
  constraint binding and updated dependencies before enabling it. A
  signature on today's reader cannot authorize a replacement by itself.
* `SourceAdapters.fromGraph` accepts the canonical safety theorem from
  induction or the safety/trace result of `checkedGraph`. Neither strategy
  appears in the conclusion. The finite witness is untrusted until checked.

## Proposed experimental command boundary

Reserve `spock check <source> --model <name> --experimental-source-certificate`
as an opt-in request. This spelling is illustrative and inactive. The driver
would bind the graph, name and requested scope, select a strategy within
budget, then verify the exact theorem and independently re-read its type,
dependencies and axioms before publishing. Require explicit consent to a
projection and display all omissions and pending obligations. Never mark a
whole request successful on partial evidence. Refusal, exhausted resources,
unresolved proof and policy failure must leave no receipt. The benchmark
checks locally generated modules only. It does not implement this gate.

## Local measurements

Use `just measure OUT LEAN DUMP` here with absolute paths, a fresh output
directory, stock Lean 4.37.0 and the surface AST dumper. The harness checks
the corpus source and graph hashes for `spock/specs/lost_update.spock`.
`times.tsv` records wall milliseconds from serial single-threaded Lean
processes. Cold builds 29 project modules in a fresh directory per model.
Warm runs reuse those imports only. Each run regenerates the candidate,
checks the theorem and audits its compiled dependencies in separate fresh
processes. OS caches and the Lean distribution remain available. Totals
exclude AST export, staging, installation and CLI overhead.

| Model | Checked result | Cold total ms | Warm totals ms | Warm Verify alone ms |
|---|---|---:|---:|---:|
| one_proc | Full safety, 3-state closure | 23074.10 | 2797.98 / 2272.78 | 1232.92 / 874.62 |
| two_procs | Full scope, 5-state trace, predicate slot 0 false | 22873.00 | 2638.24 / 2671.82 | 1032.47 / 1102.25 |

Prebuild the shared imports for the proposed flag. These six samples
estimate local cost only. All six verified roots had 5,655 constants and
1,122 imports, zero banned constants or imports and only standard axioms.
The audit also rejects search dependencies in the proof.

## Induction handoff

`TupleProof.selectContext` consumes a context and starts without reloading a
graph. Tuple, map and dispatch proofs conclude `ContextSafe` through
`establishContext`. The graph adapter still requires the exact load equation
and dispatch still needs its checked lowering bridge. A future canonical
reader must bind the execution context and starts to the same semantics.

The integrated census (`just cold` in `../census/integrated`, or `just run`
with the rebuilt tuple library) retained all 23 proofs, including 16
dispatch proofs. Every proof inventory reaches an `establishContext` theorem.
The expanded extraction scan matched all 294 prior rows (84 loaded).
Use `just projection OUT INDUCTION LEAN` here after measurement with the
integrated census output as INDUCTION. It imports the independently built
`fair_recovery::ordinary` induction proof, establishes the shared projected
claim and proves that Full and a shifted `properties@2` are impossible
(the actual omission is `properties@3`).
