# Source identities shared by the semantics and the classifier

The independent source semantics (#531) and the scope classifier (#580) name the same source occurrences. Both read only the original graph. This note fixes the shared vocabulary so that #532 and #581 can state correspondence against one set of identities. The Lean definitions are in [`SemIdentity`](../../formal/experimental/semantics/SemIdentity.lean), which imports only `Surface.Syntax`. The classifier may import it without importing the evaluator.

## Identities

| Identity | Fields | Read from |
|---|---|---|
| `Site` | unit (exported file path), span | every occurrence |
| `Selection` | entry unit, model name | the graph entry and `--model` |
| `ConstantId` | key (declared name), declaration site, optional model binding site | top-level `const` item, model `const` entry |
| `AssumptionId` | zero-based index in `assumptions`, function name, site of the list element | model `assumptions` entry |
| `RequestId` | zero-based index in `invariants`, owner, member, site of the list element | model `invariants` entry |
| `Slot` | `generated` or `request i` | state type bounds, model `invariants` entry |
| `Policy` | deadlock flag, optional site of the `deadlock` entry | model `deadlock` entry, default true |

Rules:

- Repeated assumption names and repeated invariant paths are separate occurrences, distinguished by index. Nothing is deduplicated.
- The physical slot of `request i` is `g + i`, where `g` is 1 when the state type declares any bound and 0 otherwise. The generated check is slot 0.
- A constant is named by its key. Its evaluation position is derived (dependency order, below), so it is not part of the identity.

## Observations

| Observation | Values |
|---|---|
| `Pred` | `holds`, `fails`, `fault`, `gap` |
| `LoadStop` | `constantFault key`, `assumptionFault i`, `assumptionRejected i`, `initFault`, `emptyStart` |
| `Failure` | `stepFault`, `predicateFault slot`, `predicateFalse slot`, `deadlock` |
| `Gap` | `fuel`, `construct rule span`, `name text`, `frame why` |
| `Run` (in `SemEval`) | `done states fault` with the candidates in order, duplicates kept, or `gap` |

A `Gap` is never a fault. It marks a construct outside the implemented slice, an ill-formed frame or name, or exhausted evaluation fuel. On an input the classifier places in scope, a gap is a completeness defect of the semantics, never a violation and never an exclusion.

A step observes the ordered candidate list, with duplicates kept, and a fault flag. The deduplicated successor set (first occurrence kept) is derived from it. Section 2.2 of the fragment speaks of deduplicated successors. The raw list is kept so that multiplicity and order stay observable, and a fault beside a successful branch is not lost.

## Orders the semantics fixes

- Constants: depth-first post order over the top-level `const` declarations in declaration order, each after the constants its value names (in declaration order). All are evaluated, used or not. The first fault stops loading.
- Assumptions: list order, to the first result that is not `true`.
- Atom domains: the order of the labels in the model's `type D = {..}` entry. Literal sets: canonical value order, so `{2, 0}` enumerates 0 then 2. Ranges: ascending.
- `any`: binder values outermost, in domain order, then arms in source order.
- Predicates: slot 0 (generated), then requests in list order.

## Open with the classifier

- The site of a list element is the span of its path expression inside the list. The classifier's `Request` and `Order` refusals should use the same span.
- The classifier decides scope. The semantics does not refuse: it returns a gap.
