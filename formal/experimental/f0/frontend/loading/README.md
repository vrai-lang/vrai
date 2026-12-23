# Experimental F0 source initialization, CP3–4

The intended consumer is a future source-level F0 frontend. Run
`just check OUT LANE LEAN DUMP` here with the same fresh output directory
and absolute tool arguments as the modules recipe. This rebuilds the frozen
reader, the integrated baseline and the additive loader. The scan checks
ordered start-list equality for every previous load. The report compares
both signed B0 inventories byte for byte with `e8d89a4f4`.

## What a load means

`F0.Loading.read` returns the plan alongside the outcome. Count only
`.ready` with a nonempty list after constant evaluation, range checks,
assumptions and initialization. The source and canonical graphs, projected
metadata, and pending refinement requests stay available. Each request
retains its composed position, source paths, target spec (including any
fairness) and mapping method. The loader checks endpoint signatures.
A refinement proof, a proof of state safety and execution of subsequent
actions all remain separate obligations. There is no driver activation.

`LoadingFrame` follows the frozen frame reader with declaration lookup at
the enclosing impl. It checks record shape throughout the bodies, including
named variant fields, and checks direct integer and boolean field literals.
`LoadingBounds` evaluates signed 64-bit endpoints over constants, negation,
addition, subtraction and multiplication. Exclusive upper endpoints use the
frozen checked predecessor. Empty ranges are refused. `LoadingStart`
evaluates nested direct record initializers in source order and checks
the resulting starts recursively in declaration order. Expressions outside
that extension use the frozen evaluator and can still return gaps.
Static typing of arbitrary unused expressions remains outside this check. Direct range products above 4,096 in initialization
choices are refused before the interpreter materializes the product.
Every direct range prefix must fit. An endpoint the budget checker cannot
evaluate also causes refusal, even if the interpreter can evaluate it.
All three coffee-can identities hit this limit. No starts are sampled.

## Corpus at the checkpoint

The source and export hashes cover 166 graphs and 294 ordered identities.
The first prior blocker assigns each gain to one row, even when several
features cooperate.

| Prior blocker | Identities | Additional loads |
| --- | ---: | ---: |
| Model entry | 26 | 9 |
| Record type | 41 | 14 |
| Range bounds | 28 | 11 |

50 previous loads plus 34 gains give 84 loads. Of the 26 model-entry
refusals, 22 carry 25 resolved refinement requests. Four effect-handler
bindings remain unsupported. The 12 cases exposed by the module work
account for 13 of the requests. Six initialize. The other six encounter
two method gaps, one missing option constructor, one nested record gap
and two non-scalar set gaps.

`OUT/src/loading.tsv` records every outcome, pending count, start count
and CP3 membership. `LoadingControls` kernel-checks two real inputs,
a two-file positive fixture and 21 refusals. The full census runs in the
Lean interpreter. `LoadingAudit` checks the production roots and all six
control theorems for forbidden dependencies and nonstandard axioms.
