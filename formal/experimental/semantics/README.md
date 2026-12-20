# Independent source semantics for the finite safety fragment (#531)

The observable behavior of a selected model, defined on the surface syntax alone. No module here imports a resolver, a checker, a translator, evidence or a target term. The recipe compiles against a scratch path that holds only `Surface.Syntax` and `Surface.Json`, so such an import cannot build.

| Module | Contents |
|---|---|
| `SemIdentity` | Source identities and observation types shared with the scope classifier (#580), see [source identities](../../../docs/research/source-identities.md) |
| `SemValue` | Values and signed 64-bit checked arithmetic, rounding toward zero as the Rust engine does |
| `SemFrame` | Reading the selected model's declarations and entries from the entry unit |
| `SemEval` | Pure expressions (`eval`) and action bodies (`run`), on explicit fuel |
| `SemSystem` | Load order, initialization, steps, predicate slots, diagnosis, `Safe`, `Violation` |
| `SemCheck` | Checks with soundness proofs that turn a closed state list or a trace into `Safe` or `Violation` |
| `SemControls` | Discriminating controls on quoted fixture graphs |

Run `just experimental-semantics RUNNER OUT` with the lane runner and an empty scratch directory. `just experimental-semantics-fixtures DUMP` regenerates `SemFixtures.lean` from `fixtures/*.spock` and `specs/lost_update.spock`.

Exhausted fuel, an unread construct and an ill-formed name are a `Gap`, never a fault.

Read in this slice: Booleans, integer literals in signed 64 bits, names (locals, constants, variant constructors, atom labels), `Self`/state records with spread, field reads, literal sets, sequences and indexing, table construction over a domain, lookup, `update` and `.len()`, connectives with `==>`, equality, comparisons, checked arithmetic, conditionals, `let`, `all` and `exists` over atom domains, literal sets and literal ranges, `require`, `any` with arms or blocks, helper actions on `self`, pure helper methods and closed top-level functions, `Nat` storage checks, and generated bounds on range fields and on table, set and sequence elements.

Not read yet, each a gap: the generic helper (F10), records other than the state struct, bounds nested in records, `Nat` destinations other than fields, parameters and table values, and every construct outside the fragment.
