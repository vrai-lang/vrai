# Experimental specialization independence (#551, SI-05)

The [source graph audit](SpecializationDiscovery.md) connects the production
checker to the [selector theorem](SpecializationGeneral.md). It covers
flattened guard chains, qualified declarations, resolved arguments, repeated
requests, both pending drains and the [range endpoint regressions](SpecializationGeneralDomains.lean).
See the [independent model and controls](SpecializationChallenge.md) for the
first sealed result and the distinction between disagreement, unsupported
syntax, checker rejection and exhaustion.

This is experimental evidence for the F0029 provider. The installed
certification driver is unchanged. The theorem requires a common value
environment and enclosing model constructor. Agreement under source edits
that change this context remains open, as does universal completeness.

## General pass contracts

[Independence.independent and observations](SpecializationProfile.lean)
quantify over a request type, an initial checker state, a request map and
two arbitrary finite lists containing the target. Other requests can be
added, reordered or repeated. Each request has one profile of the source,
signature and recorded sites it needs. For a certified batch, the target
gets the same typed expression or exact translation error at **every common
fuel**. Use the same value environment and enclosing core model constructor
on both sides. Evaluation, initial and next states (including empty lists
and error bits), `verifyCN`, `refuteCB` and `SafeC` then agree.

The current fragment consists of parameter paths, Boolean literals, empty
statement blocks and arbitrarily nested value conditionals. Parameters,
results and conditional layouts are Bool, Nat, Int, or sets and sequences
of Nat or Int. Supported conversions at a path are identity, Int to Nat
and Set<Int> to Set<Nat>. A request that changes the caller, the argument
values or the model around the body falls outside the verdict theorem.

| Pass | Required inputs or obligations |
| --- | --- |
| [Type allocation](SpecializationSchedule.lean) | Run `declareTypes` and `declareCallables` on the common initial state. After a duplicate-free prefix, re-reading a member's type arguments in its unit must preserve the state. Check the generic struct and arity, `monoTypes` at the owner and arguments and membership of the resulting ID in `monoDone`. The ID may differ between runs. Lean unfolds `instGeneric`, `instTysAt` and `ensureMono` to erase repeats. |
| Declaration | Each distinct order must check successfully. At the requested function key, `fnDefs` must give the source and unit and `callables` the instantiated signature. This rules out a mangled-name collision that replaces either entry. |
| [Lowering](SpecializationWrites.lean) | After `drainPending`, each selected path needs its local resolution at the path span and its type at the expression span. Each conditional needs its own type, including flattened suffixes. The keyed conversion or its absence matters at each site. The ordinary `wantAt` fallback must be empty there. |
| [Translation](SpecializationTranslation.lean) | `trBlockAt` uses the signature layouts, fixed parameter environment and the recorded sites. The proof follows production `tr` and `trAt` through recursive conversion and exhaustion. No equality of global type arrays, visitation order, translated terms or verdicts is a premise. |

`RecordingProof.certified` gives a sufficient way to establish the checker
obligations. Supply a correct local write sequence per key and show that
the checker implements an interleaving of those sequences. Lean proves that
projecting away arbitrary sibling writes preserves the target's reads.
The write interpreter uses the production suffix recorder. It projects
declaration, resolution and conversion writes onto the relevant tables.

## Production proof for four signatures

[Body.Well.recorded](SpecializationGeneral.lean) derives successful production
checking and the required records for the Nat/Int, Bool/Int, Seq and Set
pairs. For both type arguments, the source rules must type the selector
within the checker depth limit and predict the first writes at its inferred
sites. [Induction on the selector](SpecializationTree.lean) covers paths,
Boolean literals, empty statement blocks and conditionals with one or two
guards per flattened chain. Groups can nest inside blocks.

The [queue proof](SpecializationSource.lean) compares cache hits up to the
diagnostic typing log, including when a miss follows a hit. `Well.resources`
proves that each distinct argument queues one body, leaving room for the
final empty poll. `Well.observations` proves agreement for any two finite
lists of the pair's requests containing the target. [Body.originals](SpecializationInstances.lean)
applies this result to the original selector in all four families without
assuming checker success or a recording trace. Unrestricted generic
declarations, user-defined layouts and whole-model elaboration remain open.

[Provider.independent](SpecializationProvider.lean) proves separately that
the F0029 scalar provider returns the same code and execution result,
including refusal, for every occurrence when the selected source item
is unchanged. The [gate](SpecializationGate.lean) permits only `propext`,
`Classical.choice` and `Quot.sound` in the audited proofs.

## What the matrix measures

Nine deterministic families each run two targets in six orders. Each type
runs alone, with its sibling in both orders, twice around the sibling, with
an unrelated owner, and with both other requests. Only the target executes
in the model. Unselected calls still go through checking and translation.

The Rust CLI exposes the initial value through a second model with a false
invariant. The safety model has one initial state and only a guarded self-loop.
For a safe model, one generated state means refusal and two mean the step
was enabled. The Lean driver observes the same state and successors directly
and uses `verifyCN` and `refuteCB` for safety. Initial faults are separate.
Collection cases compare the entire singleton to each possible result
before projecting to an integer.

The F0029 provider from this checkout takes explicit scalar requests on
the parsed impl. Compare these with the same production body translator
used in the theorem, before inlining checks the return type again.
Collections, caller-side assignment, step refusal and safety use Rust
and the current Lean path.

The original must agree without exemptions. Separate Lean builds change
copies of its recording state. A shared Bool/Int suffix must reject the
Bool body and model. Dropping the Nat conversion must return −1 in both
bodies. Transferring it must return −1 for Nat and fault for Int. Each
control must preserve standalone observations and provider results.

## Reproduction

Run `just experimental-si05` at the repository root with the repository's
Rust toolchain, elan, Python 3.10 or later, and just. It prints the output
directory. To choose one, pass a fresh absolute path with an existing parent.
The recipe builds Spock and the parser exporter, compiles all Lean imports
from the same checkout with the Pipeline toolchain, runs the strict matrix
and checks the three corruptions in separate directories. The structural
audit precedes the closed family tables. Each module here must be covered
by the plan.

The [discovery gate](SpecializationDiscoveryGate.lean) gets parser graphs and
model names. It compares against the original driver after discovery.
The [challenge](SpecializationChallenge.md) uses separate fixtures for
rollback, resource boundaries and corrupted records. The final replay
checks each [Meters](meters) input against the SHA-256 recorded for the
first submission. It writes assessments before observations. The nested
input must have no observations file. Replaying these known inputs cannot
replace the first blind run.

`just experimental-si05-plan` takes the output path and prints the same
sequential commands for inspection. Both recipes accept an optional first
seed, additional family count and directory containing prebuilt Spock
and `examples/ast_dump`. The Gate verdicts job uses the release binaries
from the same checkout. Scheduled fuzzing adds 16 generated families.
Failure artifacts include the source programs, graphs and observations.
