# Ordered scalar match in the experimental source frontend

The consumer is [bounded F0 replay](../finite/README.md) after integrated
admission. Build from the finite directory with its `just build OUT LEAN`
recipe. Only `SemEvalMatch` and `SemSystemV2` are needed for the semantic API.
They depend on the existing source language, with no tuple or search dependency.

## Shared bridge for induction

Use `SemSystemV2.Safe g m` on the selected **admission graph**. Given
`h : SemSystemV2.lower g m = some d` and `proof : SourceSem.Safe d m`,
the term `(SemSystemV2.safe_iff h).mpr proof` proves the claim.
The reverse direction uses `.mp`. The consumer must establish exact graph
identity, including spans. For a closed, definitionally equal dispatch
graph this equation can be discharged by `rfl`. The same bridge for
violations retains the exact trace and failure. Keep the pipeline equations
and exclusions when presenting a claim about a selection.

The V2 graph semantics is defined by checked elaboration into SourceSem.
`action_correspondence` and `expression_correspondence` relate the local
ordered evaluators to the generated source expressions for every fuel,
context and environment, including gaps, disabled actions, duplicates and
faults. Both sides use the fuel schedule of nested equality tests.
`SemEvalMatch.last_key` proves that after earlier misses the last literal
must equal a scrutinee in the covered domain. This final-default optimization
assumes a value of the declared scalar type. The reader is not a general
static type checker for arbitrary malformed trees.

## Supported sites and policy

The extension handles a match at the tail of a statement-free state method
or its immediate quantified body. Other syntax retains the frozen evaluator's
behavior. Scalar selection uses source type information, including field and
indexed table reads. Patterns are integer and Boolean literals, unambiguous
nullary constructors or owner-qualified constructors, and wildcards.
Integers need a wildcard. Booleans and variants may use complete literal
coverage. Payload patterns, ambiguous names and incomplete coverage refuse.
First occurrence wins. All pattern keys are checked even after a wildcard.
A lone default still forces the scrutinee. Repeated equality comparisons
are pure and cannot evaluate an unselected body.

`SemSystemV2.compatible` establishes unchanged graph identity and both
directions of safety and violation for graphs without these sites.
`SemEvalMatch.eval_compatible` preserves every handled expression, and
`run_compatible` preserves the old action evaluator outside a match root.
The graph theorem is syntactic. It makes no claim about malformed or
unreachable matches in an otherwise executable graph.

`MatchControls` tests the ordered policy and a changed source arm against
the same closure. `MatchAudit` checks the proof and control roots with the
existing read-only dependency walker. There is no installed activation,
signature, or automatic transfer of an induction proof without its graph
equation.

## Wave 4 expanded contexts

The [Phase A finite run](../finite/phase-a.tsv) exercises a separate
consumer of the expanded loader. The V2 API above remains unchanged.
The input to `ExpandedMatch.lower` is the selected, linked and specialized
context from `F0.Loading.read`. Lowering rewrites selected state methods,
including the copies in next and invariant occurrences. It preserves the
checked starts and leaves the plan, original graph, pending mappings and
deadlock setting available. This avoids asking the frozen frame reader to
reload linked declarations it cannot represent.

* **M1.** Expand flat or-patterns in source order. Dispatch scalar patterns
  through V2, including nested match bodies. A duplicate label cannot
  supply a missing constructor. Check all alternatives before dispatch.
* **M2.** For named constructors, accept unique names, complete fields in
  declaration order and finite integer ranges only. Use positional storage
  and explicit equality tests with arm-local bindings for each payload
  tuple (at most 64 per constructor). An unmatched value reaches an
  unsupported expression. No last-row default is used. This covers the
  stuttering case in lock_hs. It assumes well-typed linked source, as
  does the original scalar evaluator. The supported sites are method and
  block tails, conditional branches, match arms, record writes and direct
  quantified tails. There is no general pattern compiler.
* **M3.** In a method's require statement, equality with the identity set
  comprehension over an atom domain can use literal labels when each
  resolves to the intended atom and no local shadows it. This is the
  finite-domain guard reached in voucher_transaction.
* **K1.** For a top-level Map, check the types of both key and value
  before deciding whether the shared generated slot exists. Either bound
  activates slot zero. The original `withinType` checks stored keys and
  values, matching the range plan in spock_engine/src/types.rs. An invalid
  stored bound fails that predicate. An absent lookup or update key
  remains an evaluator gap. Nested bounded-key maps remain unsupported.
* **K2.** `ExpandedSystem.compatible` proves equal diagnoses whenever the
  generated predicates coincide. Step faults, predicate fault/false
  priority and deadlock are preserved. This is a conditional theorem,
  with no general simulation claim about rewritten methods.

The consumer proves `Frontend.Expanded.Result` via
`Frontend.Expanded.verified` for a fixed graph, model and literal witness.
The conclusion uses the selected context, source reachability or trace,
and expanded diagnosis. Phase B still needs the canonical selection
equation and scope accounting before counting these results in the union.
