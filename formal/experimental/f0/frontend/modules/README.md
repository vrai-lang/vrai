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
linker also refuses the [names below](#names-that-an-import-could-change). The
reader handles single `Some` binders and named field shorthand. General
nested patterns and type checking of arbitrary receiver expressions remain
outside this slice. The loader still decides which expression shapes it can
evaluate.

## Names that an import could change

A linked file has new names for the declarations of the other files. Where
Spock goes by something else than the name as written, the new name could be
another declaration. All three linkers (this one, `V11Link` and
`V11LinkImports`) then refuse the source:

- an import with another name (`Red as Blue`, `foo as Red`, or `None as other`),
  if any file has a constructor with the declared or new name, or if the
  declared or new name is one that Spock reads itself, such as `Self`, `None`
  or `Ok`. Spock takes the name back to the declared one before it looks for a
  constructor. Other renamed imports are read.
- a bare call of a history or branching operator such as `once` or `possibly`
  that would become a qualified function call. The name must survive until
  the formula reader checks the operator's arguments.
- a bare name in a match arm, a field shorthand or `Some(x)`, if an imported
  type has a constructor `x` and the matched type is not known to have it, or
  not known to lack it. On an integer, `x` is a new variable. The elaborator
  knows the type and refuses what remains.
- a call `g(..)` where a local `g` is not known to be a function and the
  linked file has another `g`. Spock calls the declaration.
- an imported type `Self`, `Self` outside an `impl`, and `Alias::name(..)` if
  the type has both a constructor and a function of that name.
- in `V11LinkImports`, a shorthand ghost field `#g` beside a declaration `g`.

`import_refusals` and `import_heads` in `../cli/exercises` exercise these
refusals and valid neighbors, including a module imported as `Char`.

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
