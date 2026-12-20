# Independent source semantics for the finite safety fragment (#531)

The observable behavior of a selected model, defined on the surface syntax alone. No module here imports a resolver, a checker, a translator, evidence or a target term. The recipe compiles against a scratch path that holds only `Surface.Syntax`, `Surface.Json` and the classifier's source vocabulary, so such an import cannot build, and it rejects any other import in the core modules.

| Module | Contents |
|---|---|
| `SemObservation` | Gaps, verdicts, load stops and diagnosed failures. Source identities (request occurrences, slots, deadlock policy) come from the classifier's `ScopeIdentity` (#580), see [source identities](../../../docs/research/source-identities.md) |
| `SemValue` | Values and signed 64-bit checked arithmetic, rounding toward zero as the Rust engine does |
| `SemFrame` | Reading the selected model's declarations and entries from the entry unit |
| `SemEval` | Pure expressions (`eval`) and action bodies (`run`), on explicit fuel |
| `SemSystem` | Load order, initialization, steps, predicate slots, diagnosis, `Safe`, `Violation` |
| `SemCheck` | Checks with soundness proofs that turn a closed state list or a trace into `Safe` or `Violation` |
| `SemControls` | Discriminating controls on quoted fixture graphs |
| `SemJoint` | Joint regression: the semantics and the classifier's inventory agree on occurrences and physical slots |

Run `PYTHON=python3.12 just experimental-semantics RUNNER OUT` (any Python 3.10 or later) with the lane runner and an empty scratch directory. `just experimental-semantics-fixtures DUMP` regenerates `SemFixtures.lean` from `fixtures/*.spock` and `specs/lost_update.spock`.

Exhausted fuel, an unread construct or entry, and an ill-formed name are a `Gap`, never a fault. A step observes the candidates of `next` in order with duplicates, plus a fault flag. The fragment's successors (section 2.2, ordered and deduplicated) are `successors`, derived by keeping the first occurrence of each candidate, and the flag is the step fault. Reachability, `Safe` and `Violation` use `successors`; the raw list keeps order, multiplicity and a fault beside a success observable.

Read in this slice: Booleans, integer literals in signed 64 bits, names (locals, constants, variant constructors, atom labels), `Self`/state records with spread, field reads, literal sets, set union (left operand first, deduplicated), sequences and indexing, table construction over a domain, lookup, `update` and `.len()`, connectives with `==>`, equality, comparisons, checked arithmetic, conditionals, `let`, `all` and `exists` over atom domains, literal sets, literal ranges and literal range aliases (`type R = 1..3;`), `require`, `any` with arms or blocks, helper actions on `self`, pure helper methods and closed top-level functions, `Nat` storage checks on state fields and `Map<K, Nat>` tables (an `update` of a stored table checks its value, also when the result is transient), variant constructors with positional payloads, and generated bounds on range and range-alias fields, variant payloads and table, set and sequence elements. Range bounds are evaluated at load after the constants (alias targets, then variant payloads, then state fields); an overflowing endpoint, negation or exclusive predecessor stops loading with `boundFault`. A method or call the slice does not read is a gap before any operand runs.

Not read yet, each a gap: set intersection and difference, named variant payloads, a domain over a variant with payloads, range endpoints that are not literals (also in aliases), aliases to other types, the generic helper (F10), records other than the state struct, field types other than scalars, ranges, tables, sets and sequences, `Nat` constants, parameters, results and `let` annotations, constant values written on the declaration, model entries other than domains, bindings and the five keys, and every construct outside the fragment.
