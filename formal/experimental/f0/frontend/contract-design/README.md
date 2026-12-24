# One source safety statement for both engines

Unsigned research draft for #557 and #577. The signature count is constant
in the number of models. Proof size and checking time can grow.

`SourceStatement.lean` defines the proposed statement family

```lean
SourceDraft.Claim graph model scope [] pending outcome
```

See the [unsigned CP4 packet](../review/README.md). Pin the declaration,
reader, semantics and audited import closure once per language profile.
A job binds the original decoded graph and selected name,
then recomputes the selection in Lean. Never accept a caller-supplied
`Reader`, a swapped graph, or an existential over readers. The draft pins
`F0.Canonical.read`. The context provides the source plan, resolved frame,
elaborated actions, ordered starts and exact coverage for both engines.
The decoded graph is the trust boundary. Source parsing still needs a
separate binding at installation.

* `Full` has no omissions. `Projected first rest` has at least one. Match
  the ordered setting names and zero-based entry positions after linking
  and inheritance. Track each refinement request, target and mapping in
  `pending`, counting its setting occurrence once. A projected result covers
  state safety only. Never infer temporal, fairness, step or refinement
  success, or use `expect` as evidence. `recover_full` derives
  `F0.Canonical.Safe graph model .full` when omissions are empty.
* Require successful assumptions and all ordered starts from the reader.
  Empty initialization, false or faulting assumptions and semantic gaps
  produce no claim. A violation needs a nonempty legal trace, clean prefix
  and exact final diagnosis. Lean stores the final state first.
* `SafeC []` reduces definitionally to the earlier reachable safety predicate.
  CP4 uses canonical reachability directly. Today's
  reader refuses constraints. `refuse_constraints` rules out any nonempty
  slot independently. The reserved nonempty case requires a
  surviving start, checks invariants even at filtered boundaries, checks
  state filters before step filters and uses raw successors for deadlock.
  A filter evaluation error cannot establish safety. A boundary-only
  failure without an admitted trace gives no violation claim. A future
  reader must derive every filter from the bound source, preserving order
  and occurrences. This keeps the statement schema stable. Review the
  constraint binding and updated dependencies before enabling it. A
  signature on today's reader cannot authorize a replacement by itself.
* `SourceDraft.fromCanonical` accepts the canonical safety theorem from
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

## Historical Wave 4 measurements

Use `just measure OUT LEAN DUMP` here with absolute paths, a fresh output
directory, stock Lean 4.37.0 and the surface AST dumper. The harness checks
the corpus source and graph hashes for `spock/specs/lost_update.spock`.
`times.tsv` records wall milliseconds from serial single-threaded Lean
processes. The original cold run built 34 project modules per model.
The CP2 split added `SourceFamily`. CP4 also includes `ExpandedMatch`,
`ExpandedSystem` and `CanonicalEval`.
Warm runs reuse those imports only. Each run regenerates the candidate,
checks the theorem and audits its compiled dependencies in separate fresh
processes. OS caches and the Lean distribution remain available. Totals
exclude AST export, staging, installation and CLI overhead.

| Model | Checked result | Cold total ms | Warm totals ms | Warm Verify alone ms |
|---|---|---:|---:|---:|
| one_proc | Full safety, 3-state closure | 23630.49 | 2825.98 / 2644.07 | 1260.94 / 1164.69 |
| two_procs | Full scope, 5-state trace, predicate slot 0 false | 25600.34 | 3145.92 / 2845.25 | 1492.79 / 1327.12 |

Prebuild the shared imports for the proposed flag. These six samples
estimate local cost during concurrent census work. All six verified roots had 5,746 constants and
1,127 imports, zero banned constants or imports and only standard axioms.
The audit also rejects search dependencies in the proof.

## Induction handoff

[Canonical induction](../census/induction/README.md) supplies
`F0.Canonical.Safe` directly. For the projection regression, run
`just projection OUT INDUCTION LEAN` here after measurement, with the
canonical induction output as INDUCTION. It imports the independently
built `fair_recovery::ordinary` proof, establishes the shared projected
claim and proves that Full and a shifted `properties@2` are impossible
(the actual omission is `properties@3`).

The benchmark still uses the earlier untrusted proposal generator. Both
closure and trace checking now use `CanonicalEngines`. The proof audit
rejects frozen loader, graph lowering and search dependencies.
