# Experimental induction after composition

A model may need a separate copy of a generic function for each type,
an effect handler chosen by the model, or both. The finite reader can
check the resulting source, up to the CLI replay budget, which defaults to 10,000 states.
This experiment proves safety directly on the result of the existing
`Import.flatten` and `Compose.compose` passes.

The writer gets the same graph for both the model and the predicates.
It uses the CLI settings and takes no other input beyond the source,
its imports and the selected model. It proposes a start and step proof
and, when requested, checks of step properties and refinement maps.
Lean recomputes the passes. `Composed.bind` uses the starts from the
induction proof to show that the composition reader loaded the same
model, including the original positions of the settings and committed
handler choices. The root is `ComposeStatementV11.ImportClaim` with no
pending requests. The output reports any settings that the claim omits.

Use `just build` here with an empty build directory and stock Lean
4.37.0. The `just engine` recipe in
[the reader controls](../../v11/controls/predicates/justfile) builds
Spock and the raw surface exporter with generic functions enabled.
`just prove` takes the build, an unused output directory, Lean, the
exporter, Spock and one or more `path/to/file.spock::model` arguments.
It checks each original model with Spock without cache, re-exports the
graph and requires agreement before reporting a proof. A writer refusal
is open. A failed replay or disagreement is an error.

`just controls` takes the same paths without the model arguments.
Spock lists 12,000 states for each of `dial::roundtrip` and
`dial::checked` (two imported copies), 11,001 for `clock::running`
(a handler with a constraint), and 13,001 for `meter::climbs`
(a captured argument with a refinement map). The controls break an
invariant, a step property, a handler, a refinement and the body of an
import. They require both a failure in Spock and kernel rejection of a
certificate transferred from the passing source.

The same replay proves `effects/init_order::m` and `effects/two_counters::m`.
An induction proof does not require enumerating those states. The engine
comparison does. These are experimental proofs for fixed source inputs.
The CLI release audit excludes symbolic evidence on rewritten graphs.
The intended consumer is the experimental source certificate driver.
This recipe issues no receipt and changes no automatic totals.
