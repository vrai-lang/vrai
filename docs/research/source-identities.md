# Source identities for finite safety

Shared interface between the source-only scope classifier ([#580](https://github.com/vrai-lang/vrai/issues/580), `formal/experimental/scope`) and the independent source semantics ([#531](https://github.com/vrai-lang/vrai/issues/531), `formal/experimental/semantics`). Both name the same occurrences, so a classification and a source observation can be compared without translator output.

## Rules

- Identities come from the parsed Surface graph (`Surface.Syntax`) before selection. No resolver, translator, evidence, checker table or target term is consulted. Neither lane imports F0029 resolver or translation modules into source meaning.
- All positions are zero based.
- An **entry position** counts every entry of the selected model, whatever its kind.
- A **request index** counts the elements of one list entry. Two equal requests in one list are two occurrences.
- Absence carries no synthetic span. An absent deadlock policy is the default, true.

## Types

The Lean definitions are in `formal/experimental/scope/ScopeIdentity.lean`, which imports only `Surface.Syntax`. Either lane may import it, or mirror it with the same fields.

| Identity | Fields | Meaning |
|---|---|---|
| `UnitId` | path | The entry file. The fragment has one unit. |
| `ModelId` | unit, name | One model, named as the command line names it. |
| `RequestOcc` | list, entry, index, expr | One element of an `assumptions` or `invariants` entry. `key` is the written path, as text segments. |
| `BindingOcc` | entry, name, value | One model `const` binding. Unused bindings are kept. |
| `DomainOcc` | entry, name, labels, span | One atom domain. |
| `DeadlockPolicy` | `absent` or `explicit entry value span` | The deadlock request. |
| `GeneratedOcc` | field, name, site, span | One bounded type written in a state field. `site` is its preorder position in the field type. All generated checks share slot 0. |
| `OtherOcc` | entry, item | Any other entry, kept explicit. |

## Observations

| Type | Values | Use |
|---|---|---|
| `Verdict` | holds, fails, faults | One predicate occurrence at one state. |
| `PredicateId` | `generated i`, `invariant i` | Slot order: generated checks first, then invariant occurrences in list order, duplicates included. |
| `LoadStop` | `binding entry`, `assumptionFalse i`, `assumptionFault i`, `initFault`, `emptyStart` | The occurrence that stops loading. Constants are evaluated before assumptions, so a faulting binding outranks a false assumption. |

## Open points for the semantics lane

- Whether generated checks need a finer identity than field and preorder site (for example, one per table key).
- Whether `PredicateId` should carry the entry position as well as the index, for models that repeat a key. The classifier refuses a repeated key, so in scope the index alone is unambiguous.
