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
declarations and unsupported patterns. It does not infer constructors from
an expected type or type-check arbitrary receiver expressions. The loader
still decides which expression shapes it can evaluate.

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
| Multiple files | 43 | 16 | 0 |
| Declaration | 43 | 33 | 3 |

`OUT/src/results.tsv` records entry, model, original refusal and new result.
The ready cases are `lock::two_procs`, `increment_abstract::two_threads` and
`voucher_life_cycle::three_vouchers`. All five `ewd998` models reach the
model-entry boundary. The audit checks their retained obligations and the
qualified refinement target. No partial projection counts as loaded.
