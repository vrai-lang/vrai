# F0 module and declaration probe

`F0.Modules.resolve g model` produces one selected model and its declarations
in a single `Surface.Graph`. Pass `result.graph` to `SourceSem.load` or
`F0.loaded`. The convenience reader `F0.Modules.loaded` keeps both equations
on success, tying the selected result to the input and its actual initial states.
This is an experimental reader. It establishes neither equivalence to Rust
lowering nor safety of a loaded model.

Resolution starts with the parser graph and does no filesystem lookup. Each
file has its own lexical environment. Imports are traversed in source order,
dependencies first. Module aliases, explicit selections and globs determine
visibility. Imported declarations use the source path followed by `#` and
the declaration name, which cannot be written as a source identifier.
An importing file evaluates its own arguments. The resolver expands model
inheritance and replaces the selected spec reference with the defining
file's resolved settings. It retains fairness, constraints, refinements and
other settings even when the next reader rejects them.

Keep the full result for diagnostics. `original` retains every input node.
`files` and `entries` give the source path by output item and model-entry
position. `specs` retains named targets for refinements. `typeArguments`
identifies the source of substituted type expressions. Spans are original
byte ranges in those files. The synthetic unit has no Rust lowering verdict.

This fragment refuses ambiguous names, missing declarations, cycles,
multiple instantiations of a parameterized file, traits, tests, generic
declarations and unsupported patterns. Constructor lookup uses an expected
variant owner when available, including through type aliases, fields, map
values, function returns, model constants and patterns. Importing a module
does not open every constructor it defines. If several types in the graph
have a constructor of that name, a bare use without an expected owner is
refused. See [shared names](../canonical/README.md#shared-names-v101). The
reader handles single `Some` binders and named field shorthand. General
nested patterns and type checking of arbitrary receiver expressions remain
outside this slice. The loader still decides which expression shapes it can
evaluate.

## Names that Spock reads itself

A file may declare a name that Spock also reads itself, such as a variant with
constructors `Some` and `None`, or `type u8 = | Start | Stop`. The linker
renames declarations, so a built-in name that it took for one would mean
something else in every later step. `ModuleWalk.lean` has the rules in one place
(`Scope.keepsType`, `optionCtor` and `Scope.textCallee`), and the two linkers of
`../v11` use the same definitions. This reader keeps a bare `Some` or `None` only
where the hint is an `Option`. It refuses the other uses beside such a variant,
and leaves them to the v1.1 linkers. The controls are in
`../cli/exercises/prelude_names.py`.

## Imported names

An import can rename a declaration. Spock first takes the bare name back to the
declared one, and only then looks for a constructor. After
`use a::{Color, Red as Blue}`, a bare `Blue` is `Color::Red`, in an expression
and in a match arm. `Scope.declared` in `ModuleWalk.lean` is that step, and the
linkers of `../v11` use it too. On a variant the linker checks both the
declared and written names (`Scope.isCtor`). When the type rules out a variant,
a lowercase pattern binds a new local (`Scope.bindsPattern`). For example,
`match 1 { red => red }` returns 1 even with `Red as red` in scope.

The linkers refuse the following uses.

* A field shorthand such as `Full { low }` where `low` could be a constructor.
  In Spock it is a pattern of that name.
* An import that renames a declaration to or from `Some` or `None`.
* A constructor name that an import gives to a function, a constant or a type.

An alias of a type gives access to its constructors and not to its functions. The
linkers put the type in place of the alias, so `Hue::Red(1)` is refused if the
type has both a constructor and a function `Red` (`Scope.throughAlias`).

A callee follows `Scope.calling`. Spock calls a local only if it is a function,
so in `fn h(g: Int) -> Int { g(g) }` the callee is the file's own function `g`.
In an imported file, a callee that is a local of unknown type is refused, and so
is one whose type an import could give. The
controls are in `../cli/exercises/import_names.py`.

## Reproduction

Run the local `just probe OUT LANE LEAN DUMP` recipe with a fresh absolute
directory under `/private/tmp`, the fleet Lean guard, stock Lean 4.37.0 and
the Surface AST exporter. It checks all 166 source and export hashes against
the F0 census before testing the 86 original import and declaration refusals.
The controls include two independent positive multi-file fixtures. Malformed
graphs are constructed after parsing so the resolver sees the invalid input.
The audit imports the existing dependency inspector separately from the reader.

| Original refusal | Models | Resolved | Loaded |
| --- | ---: | ---: | ---: |
| Multiple files | 43 | 33 | 0 |
| Declaration | 43 | 34 | 3 |

`OUT/src/results.tsv` records entry, model, original refusal and new result.
The ready cases are `lock::two_procs`, `increment_abstract::two_threads` and
`voucher_life_cycle::three_vouchers`. All five `ewd998` models reach the
model-entry boundary. The audit checks their retained obligations and the
qualified refinement target. No partial projection counts as loaded.

## Kernel checks on the integrated frontend

Run `just kernel OUT LANE LEAN DUMP` with the same arguments in a fresh
directory. It includes the probe, rebuilds the unchanged integrated adapter
and extractors, and compares all 294 identities with the reviewed census at
`96e819429`. `OUT/src/integrated.tsv` gives the stage, reason and metadata
exclusions. The scan neither runs induction nor issues any certificate.

`moduleParts_eq` and `hasChar_eq` prove agreement with the stock Lean 4.37
operations on arbitrary strings. The structurally recursive splitter uses
the same raw UTF-8 positions and a decreasing budget for the two-byte
separator. The production resolver imports neither the controls nor the
dependency inspector.

The kernel checks use quoted original parser graphs. They cover the imported
child's start value and inherited exclusions, the grandchild's constraint
refusal, constructor shadowing and rejection without an expected owner.
The six `KernelLoads` theorems require integrated admission followed by
successful source loading with a nonempty start list. The 16 other corpus
theorems require successful module resolution only. Twelve then meet an
unresolved model entry, three a record-type gap and one a constraint
refusal. Integrated loads stay at 50, including eight extraction admissions.
`KernelAudit.log` lists the axioms and transitive inventories for all 28
theorems, including the two string compatibility results.
