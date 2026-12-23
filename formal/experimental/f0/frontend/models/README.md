# Model composition for the experimental F0 source frontend

The intended consumer is the F0 source loader before fragment selection.
Run `just frontend-models OUT LEAN DUMP` from `formal/experimental/f0` with a
fresh absolute output directory, stock Lean 4.37 and the absolute path to
`surface_ast_dump`. The recipe checks the recorded census hashes and identities,
builds in isolation and writes `models.tsv`, `ModelAudit.log` and the theorem
inventories under `src/`. It reads the existing inventory walker unchanged.

## Consumer contract

* `F0.Models.compose` handles one source file and one selected model. This is
  syntactic resolution. It preserves the source graph, original zero-based
  item and entry positions, spans and root-to-child lineage. A new key
  appends a slot. Replacement keeps its position and takes the winning
  declaration, even for an empty list. A new spec clears inherited init,
  next and fairness unless supplied in the same model, as in Rust
  `spock_types/src/lower.rs::resolve_model`.
* `Composition.flatten` is the full single-model graph. Declaration initializers
  become bindings in declaration order after the model slots. The default
  `.rust` policy follows `declare_consts`, rejecting attempts to rebind
  initialized declarations. Child bindings can replace inherited bindings.
  The separate `.overridableDefaults` experiment allows overriding initializers.
  It is outside Rust correspondence and excluded from the census.
* `Composition.frameGraph` is the initialization projection. Its entry indices
  address `positions`. The consumer must carry `pending` for separate handling
  of expect, inductive, symmetry, properties, step_properties, fairness and
  rankings. The full graph retains all these entries. Unknown settings,
  constraints and unsupported entries still reach the refusing reader.
  Neither rendering reuses the exporter's original lowering verdict.
* Use `resolve` for checked loading. It requires `F0.loaded` and carries the
  exact `SourceSem.load` equation for this projection. Effective constant
  values are checked by the source evaluator. This does not establish Rust
  static typing of every branch or verify deferred requests. Consumers must
  discharge those requests and relate projected positions to original ones
  before drawing any conclusion about the full source.

## Checks

The three target graphs are quoted from unchanged exports. Kernel computations
check flag values and invariant counts for every model, plus both explicit
clears in `clean_native`. The corpus scan is diagnostic. Compare the original,
flattened and projected columns separately. A successful load establishes
initialization only. Parsing, export, graph decoding and quotation are trusted.
No driver selection or safety issuance is enabled.
