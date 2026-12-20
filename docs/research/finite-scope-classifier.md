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

**Checked against the declarations.** `ScopeSyntaxCheck.lean` reads the constructors of the Surface inductives from the environment. It builds sample values in which every field holding syntax carries a marker with its own span. Two theorems, checked by the kernel, state that the traversal lists every marker:

- `children_listed` covers `Node.children` for each of the six node kinds;
- `item_roots_listed` covers `itemBodySites` for every item that is not skipped.

`skipped_refused` proves that skipped trait, spec and interface items and trait impls are refused at their item sites. Test, use and model items are skipped for the reasons above. A field added to `Surface.Syntax` gets a marker that no traversal lists, so the theorem stops elaborating.

`Sub` and `Root` remain the vocabulary of `covered`. `children_complete` and `root_sites` tie them to the two checked traversals.

**Mutation controls.** `just experimental-scope-mutants RUNNER OUT` runs after the gate. It applies each mutation below to a scratch copy, checks that the modules before `ScopeCoverage` still build, and requires `ScopeCoverage` to fail:

- T1 drops the outcome block of `random` from `Node.children`.
- T2 drops alias bodies from `itemBodySites`.
- M1 drops the qualified-path guard on `init` and `next`.
- M2 drops the Boolean guard on `deadlock`.
- M3 drops the request element sites.
- S1 and S2 drop the `random` outcome child and impl type arguments, and require `ScopeSyntaxCheck` to fail.

The gate builds the unmutated targets green. Trait arguments on an impl are now refused, like a trait path.

**Members, the invocation and entry values.**

- `covered_members` covers every impl function and derived function.
- `covered_invocation` covers the invocation: one entry file, no `use` items, exactly one selected model, the opt-in, and options that each pass.

Model entry values other than constants are not roots. `entry_value` proves that an admitted `set` entry is `init` or `next` with a qualified path, `deadlock` with a Boolean literal, or a request list. `covered_elements` proves that every element of every request list is an element site whose test passed.

## Subtraction operands

`-` is both integer subtraction and set difference. The classifier tells them apart by a source-derived kind for each operand:

- integer literals, arithmetic, `.len()`;
- reads of state fields, parameters, local bindings and constants of `Int`, `Nat`, range or range alias type;
- table lookups whose value type is one of those;
- conditionals whose branches agree.

The kind comes from declared types in the source only. A subtraction is admitted only when both operands are integers. Every other subtraction is refused, whether its operands are sets or of unknown kind. A union is admitted only when both operands are sets.

## Depth bound

**Decision: 128 syntax levels.** The controls now use 128, down from the provisional 256.

The classifier counts nesting of syntax nodes: each expression, block, statement, binder, type or argument is one level. Two other budgets apply to the same inputs.

| Budget | What it counts | Limit |
|---|---|---|
| Classifier | syntax levels | 128 |
| Checker `checkDepth` | recursion steps of the plain checker | 100000 |
| Resolver `ModelResolve.expression` | `visit` fuel | 256 |

**Evidence.**

- **Measured.** Across all 168 inputs, the deepest is `sailfish` and `bcast_folklore` at 19 levels; `barriers` follows at 18. The inputs are every `spock/specs` model, every scope fixture and every F0029 fixture. They were measured with the classifier's own `nesting`, over every item root and every model entry value, whether in scope or not. That leaves a margin of more than six times.
- **Resolver, by reading `visit`.** The resolver spends one unit of fuel per expression level, and one more when it narrows a natural to an integer at the same node. A `let` value costs one unit, while the classifier counts the block, the statement and the value as three levels. So reaching a node at syntax depth `k` costs the resolver at most `2k`, and 128 levels fit its 256. This is an argument from the code, not a theorem. The firewall keeps resolver modules out of this lane, so proving it belongs to the resolver.
- **Checker.** Its budget of 100000 is far above both numbers.

`covered` holds for any budget, so the bound can change without reopening coverage. A `Depth` refusal at 128 is a scope exclusion and is witnessed like any other.

## Ledger controls and translator outcomes

The ledger is stated for an arbitrary `Translator`, a function from the input and invocation to whether it certified the selection. `row_excluded` and `row_defect` hold for every translator, so no theorem depends on what a translator does. No translator runs in this lane: the binary built here has no certify command. The controls name the stubs they supply. `recordedRefusal` restates the round 5 record that the translator refused `helper_bound`, `lifts` (`tfw6qz`) and `local_let`, and `acceptsAll` stands for a translator that accepts the forward call. The controls show that such inputs are completeness defects and never exclusions. They do not show what the translator does today.
