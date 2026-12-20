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

Every option is a site of the catalog. `covered_invocation` proves that an input in scope selects one certification mode, names one model and passes every option test in that mode. A receipt's binding records the mode, so a proof-only receipt never binds an engine-linked run, nor the reverse.

- **Proof-only**: `--experimental-certify`. The search is the Lean pilot's own, with no engine.
- **Engine-linked**: `--experimental-certified-run --experimental-require-certification`, the strict certified run on main (`certified_strict.rs`). The engine's explicit search runs, and its result is then checked.

`modeOf` gives the mode: proof-only when the proof-only flag is present and neither engine flag is, engine-linked when both engine flags and `--model` are present, the proof-only flag is not, and no option repeats. Anything else selects no mode, and the options are then tested as proof-only ones, so an engine flag is the first refusal.

### Proof-only

The table classifies each option the certify command accepts (its `unsupported_option` list), checked against the command's own parsing. Any other option is refused with `setting`.

| Option | Classification |
|---|---|
| `--experimental-certify=finite` | in scope |
| `--experimental-certify`, or `=auto` | in scope. Auto resolves to finite exactly when there is no `--witness`, no `--family` and no strengthening list, and all three are refused. |
| `--experimental-certify=replay`, `=inductive`, `=parametric` | refused, `setting "experimental-certify"` |
| `--witness FILE` | refused, `setting "witness"`. With auto it selects replay, and with finite the command refuses it. |
| `--family CARRIER` | refused, `setting "family"`. With auto it selects parametric. |
| `--max-distinct N` | in scope for `1 <= N <= 1024`, else refused |
| `--model NAME` | in scope when it names the selected model, else refused |
| `--root`, `--json`, `--no-cache` | in scope |
| `--experimental-certified-run`, `--experimental-require-certification` | refused, `setting` with the flag's name |
| no opt-in | refused, `setting "experimental-certify"` |

### Engine-linked

The strict path removes `--experimental-require-certification` and hands the rest to the collector (`certified_run.py`). The collector parses `check`, `--experimental-certified-run`, one file, `--model` (required) and `--root` with an argument parser that has abbreviations off and raises on anything else, and it fixes every search setting itself: the VM backend, one worker, no cache, no GPU, no `max-distinct`, no cone of influence or partial order reduction, expectations ignored. Nothing can request a witness, a family, replay or a parametric run, so an admitted invocation is one explicit finite search.

| Option | Classification |
|---|---|
| `--experimental-certified-run`, `--experimental-require-certification`, both bare | in scope together. Either alone selects no mode: the run flag alone is the legacy collector, whose exit is the search's. |
| either flag with a value | refused, `setting` with the flag's name |
| `--model NAME` | required, exactly once. In scope when it names the selected model, else refused. Without it no mode is selected; refused at the engine flag. |
| `--root DIR` | in scope |
| `--experimental-certify` as well | no mode; refused at the engine flag |
| any option repeated | no mode; refused at the engine flag |
| `--witness`, `--family`, `--json`, `--no-cache`, `--max-distinct` or any other | refused, `setting` with the option's name |

A strengthening list (`inductive`) is refused at its model entry as `strengthening`.

## Source order

The catalog is sorted stably by source position before the first refusal is chosen. The sort is an insertion sort, structurally recursive so that the kernel can evaluate the classifier on a concrete graph; `ordered_eq_mergeSort` proves it equal to the library's stable merge sort, which is defined by well-founded recursion and does not reduce in the kernel. Mutant R2 makes the insertion unstable and breaks that proof. Of two refusals of one rank, the one earlier in the source is first. Sites at one position keep their traversal order, a node before its children. The checks that close a model's entry list sit at the end of the model. The `push_order` control has two unsupported calls of one rank, in a closed function and in a later state impl. The one in the closed function is first.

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

`skipped_refused` proves that skipped trait, spec and interface items and trait impls are refused at their item sites. Test, use and model items are skipped for the reasons above. A field added to `Surface.Syntax` gets a marker that no traversal lists, so the theorem stops elaborating. The sampler fails closed. It unfolds definitions first, then scans every other inductive's constructor fields. A field that reaches syntax through anything but a list, an option, a pair or a Surface inductive is an error. Four probes are the controls: an `Array`, an `abbrev` alias, a `def` alias, and a structure outside `Surface` that wraps an expression. An impl is checked on both of its branches, as written and with one type parameter.

`Sub` and `Root` remain the vocabulary of `covered`. `children_complete` and `root_sites` tie them to the two checked traversals.

**Mutation controls.** `just experimental-scope-mutants RUNNER OUT` runs after the gate. It applies each mutation below to a scratch copy, checks that the modules before `ScopeCoverage` still build, and requires `ScopeCoverage` to fail:

- T1 drops the outcome block of `random` from `Node.children`.
- T2 drops alias bodies from `itemBodySites`.
- M1 drops the qualified-path guard on `init` and `next`.
- M2 drops the Boolean guard on `deadlock`.
- M3 drops the request element sites.
- S1 to S4 require `ScopeSyntaxCheck` to fail. They drop the `random` outcome child, impl type arguments, the sampler's fail-closed check and the signatures on the generic impl branch.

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

**Decision: 127 syntax levels.** The controls now use 127, down from the provisional 256.

The classifier counts nesting of syntax nodes: each expression, block, statement, binder, type or argument is one level. Two other budgets apply to the same inputs.

| Budget | What it counts | Limit |
|---|---|---|
| Classifier | syntax levels | 127 |
| Checker `checkDepth` | recursion steps of the plain checker | 100000 |
| Resolver `ModelResolve.expression` | `visit` fuel | 256 |

**Evidence.**

- **Measured.** Across all 168 inputs, the deepest is `sailfish` and `bcast_folklore` at 19 levels; `barriers` follows at 18. The inputs are every `spock/specs` model, every scope fixture and every F0029 fixture. They were measured with the classifier's own `nesting`, over every item root and every model entry value, whether in scope or not. That leaves a margin of more than six times.
- **Resolver, by reading `visit`.** The resolver spends one unit of fuel per expression level, and one more when it narrows a natural to an integer at the same node. A `let` value costs one unit, while the classifier counts the block, the statement and the value as three levels. So reaching a node at syntax depth `k` costs the resolver at most `2k`. At 128 levels a constant root would need exactly 256 fuel, with no margin, so the bound is 127, which needs at most 254. This is an argument from the code, not a theorem. The firewall keeps resolver modules out of this lane, so proving it belongs to the resolver.
- **Checker.** Its budget of 100000 is far above both numbers.

`covered` holds for any budget, so the bound can change without reopening coverage. A `Depth` refusal is a scope exclusion and is witnessed like any other.

Refusing an input that is too deep is sound: it only narrows the admitted language. The only risk from a bound that is too low is completeness, an input the graduation could have admitted. The corpus measurement bounds that risk.

## Ledger controls and translator outcomes

The ledger is stated for an arbitrary `Translator`, a function from the input and invocation to whether it certified the selection. `row_excluded` and `row_defect` hold for every translator, so no theorem depends on what a translator does. No translator runs in this lane: the binary built here has no certify command. The controls name the stubs they supply. `recordedRefusal` restates the round 5 record that the translator refused `helper_bound`, `lifts` (`tfw6qz`) and `local_let`, and `acceptsAll` stands for a translator that accepts the forward call. The controls show that such inputs are completeness defects and never exclusions. They do not show what the translator does today.
