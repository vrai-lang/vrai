# Finite safety scope classifier

The source-only classifier for [#580](https://github.com/vrai-lang/vrai/issues/580) lives in `formal/experimental/scope`. It reads the parsed graph, the model name and the command line options. It never reads resolver, translator or evidence output. Run `just experimental-scope RUNNER OUT` from that directory.

## Graduation widening

The owner admitted two constructs into the first graduation:

- **Literal range aliases**, such as `type Slot = 0..2;`. An alias takes no type parameters, both endpoints are integer literals, and it sits with the atom carriers, before any variant. Its range is a generated bound wherever a state field type names it, a map key included, just as a written range is.
- **Finite set union**, `s | t`, when the declared source types make both operands sets, in bodies and in model constant values (`const_union`).

`guarded`, `exposed` and the F0029 `publish` model (`workers`) are in scope. `exposed` faults in the plain checker, which does not change its classification.

## Witnessed exclusions

Each family below stays outside the first graduation. On a plain-checked input, the classifier gives each one a witnessed first refusal. A translator that accepts the input does not change that refusal.

| Family | Refusal | Control |
|---|---|---|
| Set difference, `s - t` on sets, in bodies and in constant values | `expression "set difference"` at the operator | `sets_field`, `sets_local`, `sets_len`, `const_diff` (`sub_shapes` and `generic_sub` keep integer subtraction in scope) |
| Set intersection, `s & t` | `expression "set or bit operator"` at the operator | `sets_meet` |
| Computed range endpoints, `type Slot = 0..1 + 1;` | `bounds` at the endpoint | `alias_computed` |
| Parameterized top-level functions, `fn same(v: Bool) -> Bool` | `declaration` at the function | `top_fn` |
| Parameterized variants, `type Mode<T> = ...` | `generic` at the declaration | `generic_variant` |
| Sequences of non-integers, `Seq<Bool>` | `declaration "Seq"` at the type | `seq_bool` |
| A generic helper with more than one function | `generic` at the impl | `generic_two` |
| A generic helper specialized at a non-scalar type | `generic` at the specialization | `generic_set` |
| Sequence literals of non-integers, nested included | `expression "sequence"` at the literal | `seq_bool_lit`, `seq_seq` |
| Variant constructors in constant values | `constValue "variant"` at the constructor | `const_variant` |

Set difference was a classifier defect: the earlier test recognized only set literals, so two set-valued field reads escaped it. It is fixed by the operand kinds below. Set difference stays excluded and is not admitted by this widening. General top-level functions come later. They need call semantics with argument evaluation order, recursion refusal across function and helper calls, and the depth adequacy result below.

## Invocation

The invocation must opt in with `--experimental-certify` (empty or `finite`). A `--model` option must name the selected model. Both are sites of the catalog, so an invocation without the opt-in, or with a conflicting model option, is refused with `setting`.

## Source order

The catalog is sorted stably by source position before the first refusal is chosen. Of two refusals of one rank, the one earlier in the source is first. Sites at one position keep their traversal order, a node before its children. The checks that close a model's entry list sit at the end of the model. The `push_order` control has two unsupported calls of one rank, in a closed function and in a later state impl. The one in the closed function is first.

## Site coverage

`ScopeCoverage.lean` proves that the catalog the classifier receives visits every relevant source occurrence. The proof does not rest on the traversal's own list of children.

- `Sub` is the immediate-subterm relation of the Surface syntax. It is written field by field from `Surface.Syntax`, with one constructor for each field of each syntax constructor that holds an expression, block, statement, binder, type or argument. `children_complete` proves that the traversal's `Node.children` lists every such subterm.
- `preorder_reach` proves that a preorder with any budget visits every node below its root, or emits a cut on the way.
- `Root` lists, field by field, every place where the entry unit holds syntax:
  - impl type arguments, and the parameters, results and bodies of impl functions;
  - top-level functions;
  - struct fields and derived functions;
  - positional and named variant payloads;
  - range alias bodies;
  - constant types and values;
  - constant entries of the selected model.

  `root_sites` proves that each root's preorder is part of the body sites.
- `covered` combines these results. For an input in scope, every node at any depth below any root is a site of the catalog, and its test passed. A node deeper than the budget leaves a cut site, and the cut refuses the input. `covered_items` and `covered_entries` give the same result for every item of the entry unit and every entry of the selected model.

A traversal that skipped a field would leave a node with no site, so `covered` would fail to prove. Some items are not roots:

- Test and use items hold no syntax that a model check reads, and a use item is refused anyway.
- Trait, spec and interface items, trait impls and bounded impls are refused at their item sites.
- Models other than the selection are not read.

**Trust base.** `Sub` and `Root` are correct by inspection against `Surface.Syntax`. Nothing generates them from the syntax.

**Mutation controls.** `just experimental-scope-mutants RUNNER OUT` runs after the gate. It applies each mutation below to a scratch copy, checks that the modules before `ScopeCoverage` still build, and requires `ScopeCoverage` to fail:

- T1 drops the outcome block of `random` from `Node.children`.
- T2 drops alias bodies from `itemBodySites`.
- M1 drops the qualified-path guard on `init` and `next`.
- M2 drops the Boolean guard on `deadlock`.
- M3 drops the request element sites.

The unmutated `ScopeCoverage` is built green by the gate.

**Not covered by a lemma yet.**

- Impl members, options and invocation sites have sites, but no coverage lemma states it.

Model entry values other than constants are not roots. `entry_value` proves that an admitted `set` entry is `init` or `next` with a qualified path, `deadlock` with a Boolean literal, or a request list. `covered_elements` proves that every element of every request list is an element site whose test passed.

## Subtraction operands

`-` is both integer subtraction and set difference. The classifier tells them apart by a source-derived kind for each operand:

- integer literals, arithmetic, `.len()`;
- reads of state fields, parameters, local bindings and constants of `Int`, `Nat`, range or range alias type;
- table lookups whose value type is one of those;
- conditionals whose branches agree.

The kind comes from declared types in the source only. A subtraction is admitted only when both operands are integers. Every other subtraction is refused, whether its operands are sets or of unknown kind. A union is admitted only when both operands are sets.

## Provisional depth bound

The syntactic depth bound is **provisional at 256**. It is not frozen.

The classifier counts nesting of syntax nodes: each expression, block, statement, binder, type or argument is one level. The resolver's `visit 256` and the checker's `checkDepth` count different operations, so the same number does not mean the same limit.

The bound is frozen only after two steps:

1. Measure the deepest in-scope input in every input set of the #536 ledger.
2. Prove that every input within the bound fits both of those budgets.

Until then, a `Depth` refusal is evidence of a provisional limit. The controls on each side of the bound use the measured nesting of `lost_update`, which is 8. `covered` holds for any budget, so freezing the bound does not reopen coverage.

## Ledger controls and translator outcomes

The ledger is stated for an arbitrary `Translator`, a function from the input and invocation to whether it certified the selection. `row_excluded` and `row_defect` hold for every translator, so no theorem depends on what a translator does. No translator runs in this lane: the binary built here has no certify command. The controls name the stubs they supply. `recordedRefusal` restates the round 5 record that the translator refused `helper_bound`, `lifts` (`tfw6qz`) and `local_let`, and `acceptsAll` stands for a translator that accepts the forward call. The controls show that such inputs are completeness defects and never exclusions. They do not show what the translator does today.
