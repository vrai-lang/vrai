# Source identities for finite safety

Shared interface between the source-only scope classifier ([#580](https://github.com/vrai-lang/vrai/issues/580), `formal/experimental/scope`) and the independent source semantics ([#531](https://github.com/vrai-lang/vrai/issues/531), `formal/experimental/semantics`). Both name the same occurrences, so a classification and a source observation can be compared without translator output.

## Rules

- Identities come from the parsed Surface graph (`Surface.Syntax`) before selection. No resolver, translator, evidence, checker table or target term is consulted. Neither lane imports F0029 resolver or translation modules into source meaning.
- All positions are zero based.
- An **entry position** counts every entry of the selected model, whatever its kind.
- A **request index** counts the elements of one list entry. Two equal requests in one list are two occurrences.
- Absence carries no synthetic span. An absent deadlock policy is the default, true.

## Types

The Lean definitions are in `formal/experimental/scope/ScopeIdentity.lean`, which imports only `Surface.Syntax`. The semantics lane imports it directly. It also provides `Scope.decEqSpan`, so the semantics needs no derived instance of its own.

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
| `Slot` | `generated` or `request i` | A predicate slot by identity. |

## Physical slots

`Slot` is `generated` or `request i`. `Slot.physical` puts every generated check in slot 0, which exists when the state struct writes any bound, and request occurrence `i` in slot `i`, shifted by one when slot 0 exists. `slots` lists a selection's slots in physical order. Duplicate requests keep separate slots.

## Observations

Observation types (predicate verdicts, load stops, failures and gaps) belong to the semantics lane and are not part of this module. A load stop names its occurrence with these identities: a binding by its name and entry position, an assumption by its index.

## Joint regression

`formal/experimental/scope/ScopeJoint.lean` compiles against both the classifier's inventory and the semantics' frame and load, on one exported fixture with two models. It checks duplicate invariants, repeated assumptions (index, name and element span), two generated bounds sharing slot 0, the physical slots and the number of predicate slots evaluated at a start, a faulting constant named by both, and the implicit deadlock policy. A per-bound slot assignment and a dropped duplicate both fail it. A second fixture has a variant payload bound as its only request. Both sides place it in slot 0 and count the selection as bounded. Run `just experimental-scope-joint RUNNER OUT SEMANTICS` after `just experimental-scope RUNNER OUT`.

## Receipt binding (#581)

`formal/experimental/scope/ScopeReceipt.lean` is the interface between the classifier and the source verdict theorems. A `Binding` is everything a finite outcome is about: the model, the settings as written, the invariant and assumption occurrences in order with duplicates (`OccId`: list, index, entry, path, span), the generated checks, the deadlock policy and the physical slots. `Bound lim g call b` holds when `b` is the binding the classifier admitted for the verifier's own graph and invocation. It is decidable. `Binding.reads` turns a failure in physical slot numbering (`Physical`, mirroring the semantics' `Failure`) into a source outcome: the generated checks, one invariant occurrence, a fault at a slot or a step fault, or an enabled deadlock. `Receipt.accepts` requires the binding, that reading, and the semantics' own check of the states or trace.

A binding also records the certification mode, proof-only or engine-linked. `reads_iff` states the reading of each `Physical` constructor independently, and `bound_deadlock` proves that a bound receipt's deadlock policy is the selected model's first written `deadlock` setting (`deadlockSetting`), which the semantics can prove of its frame. `Bound` is decided by the kernel on a quoted graph: `ScopeReceiptJoint.lean` proves the lost update's two engine-linked bindings by `decide +kernel`, and composes them with the semantics' replay and closure checks into `two_procs_source_violation` and `one_proc_source_safe`, with no binding hypothesis. Its evidence check is the semantics' `checkReported`, so a failure is certified only when the engine's order names it too; `disputed_trace` refuses the `false_then_fault` trace whichever failure it reports. Its controls reject a dropped trace state, a changed guard, a dropped closure state, a substituted model, a wrong slot and a proof-only binding; the changed guard and the substituted model each have one variant refused by the binding alone and one by the evidence alone. `ScopeReceiptAudit.lean` and `ScopeReceiptJointAudit.lean` pin every statement and axiom list with `#guard_msgs`.

`just experimental-scope-bind RUNNER OUT INSTALLATION` exercises an installed driver: it certifies three models with the installed CLI, re-exports each input with the installation's exporter, computes the binding from that export alone with the `ScopeBind` leaf, and matches the report against it: the options parsed from the command it ran, the mode against the report's policy and engine, the ordered requests, the exact mandatory rows, and for a violation the failure reason, the slot, and that no equal request sits at an earlier slot. Controls tamper with each and must not match. The report carries no per-assumption or per-generated-check identity, so those are compared through the mandatory rows and the generated failure's slot 0 only. The installed report names a request by its resolved definition's site, not the written occurrence's, so two equal requests share a site there and are told apart by occurrence index and setting position only.

The semantics consumes it as two theorems with a `Bound` premise: closure, giving `Safe g call.model`, and replay, giving `Violation g call.model tr f` where `b.reads f` is the claimed source outcome. `ScopeReceiptControls.lean` rejects a substituted model, the two equal `State::bounded` occurrences exchanged, a changed setting, a dropped generated check, and a false slot read as the same request at another index.

## Open points for the semantics lane

- Whether generated checks need a finer identity than field and preorder site (for example, one per table key).
- Whether a slot should carry the entry position as well as the index, for models that repeat a key. The classifier refuses a repeated key, so in scope the index alone is unambiguous.
- The site of a list element is the span of its path expression inside the list. `Request` refusals use the same span.
