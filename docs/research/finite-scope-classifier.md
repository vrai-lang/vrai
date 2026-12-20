# Finite safety scope classifier

The source-only classifier for [#580](https://github.com/vrai-lang/vrai/issues/580) lives in `formal/experimental/scope`. It reads the parsed graph, the model name and the command line options. It never reads resolver, translator or evidence output. Run `just experimental-scope RUNNER OUT` from that directory.

## Graduation widening

The owner admitted two constructs into the first graduation:

- **Literal range aliases**, such as `type Slot = 0..2;`. An alias takes no type parameters, both endpoints are integer literals, and it sits with the atom carriers, before any variant. Its range is a generated bound wherever a state field type names it, a map key included, just as a written range is.
- **Finite set union**, `s | t`, when the declared source types make both operands sets.

`guarded`, `exposed` and the F0029 `publish` model (`workers`) are in scope. `exposed` faults in the plain checker, which does not change its classification.

## Witnessed exclusions

Each family below stays outside the first graduation. On a plain-checked input, the classifier gives each one a witnessed first refusal. A translator that accepts the input does not change that refusal.

| Family | Refusal | Control |
|---|---|---|
| Set difference, `s - t` on sets | `expression "set difference"` at the operator | `sets_field`, `sets_local`, `sets_len` |
| Set intersection, `s & t` | `expression "set or bit operator"` at the operator | `sets_meet` |
| Computed range endpoints, `type Slot = 0..1 + 1;` | `bounds` at the endpoint | `alias_computed` |
| Parameterized top-level functions, `fn same(v: Bool) -> Bool` | `declaration` at the function | `top_fn` |
| Parameterized variants, `type Mode<T> = ...` | `generic` at the declaration | `generic_variant` |
| Sequences of non-integers, `Seq<Bool>` | `declaration "Seq"` at the type | `seq_bool` |
| A generic helper with more than one function | `generic` at the impl | `generic_two` |

Set difference was a classifier defect: the earlier test recognized only set literals, so two set-valued field reads escaped it. It is fixed by the operand kinds below. Set difference stays excluded and is not admitted by this widening. General top-level functions come later. They need call semantics with argument evaluation order, recursion refusal across function and helper calls, and the depth adequacy result below.

## Invocation

The invocation must opt in with `--experimental-certify` (empty or `finite`). A `--model` option must name the selected model. Both are sites of the catalog, so an invocation without the opt-in, or with a conflicting model option, is refused with `setting`.

## Source order

The catalog is sorted stably by source position before the first refusal is chosen. Of two refusals of one rank, the one earlier in the source is first. Sites at one position keep their traversal order, a node before its children. The checks that close a model's entry list sit at the end of the model. The `push_order` control has two unsupported calls of one rank, in a closed function and in a later state impl. The one in the closed function is first.

## Subtraction operands

`-` is both integer subtraction and set difference. The classifier tells them apart by a source-derived kind for each operand:

- integer literals, arithmetic, `.len()`;
- reads of state fields, parameters, local bindings and constants of `Int`, `Nat`, range or range alias type;
- table lookups whose value type is one of those;
- conditionals whose branches agree.

The kind comes from declared types in the source only. A subtraction is admitted only when both operands are integers. Every other subtraction is refused, whether its operands are sets or of unknown kind. A union is admitted only when both operands are sets.

## Provisional depth bound

The syntactic depth bound is provisional at 256. The classifier counts nesting of syntax nodes: an expression, block, statement, binder, type or argument is one level. The resolver's `visit 256` and the checker's `checkDepth` count different operations. The bound is frozen only after two things:

- measuring the deepest in-scope input of every input set in the #536 ledger;
- proving that every input within the bound fits both of those budgets.

Until then, `Depth` refusals are evidence of a provisional limit, and a control on both sides of the bound uses the measured nesting of `lost_update`.

## Ledger controls and translator outcomes

The ledger rows in `ScopeControls.lean`, including the round 5 `tfw6qz` reconstruction (`lifts`), take the translator outcome as an argument. The controls supply `false` for the inputs the current translator refuses. They do not run the translator. They show that such an input is a completeness defect and never an exclusion, whatever translator outcome is supplied. They do not show what the translator does today. The classifier never reads that outcome.
