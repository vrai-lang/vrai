# Experimental specialization independence (#551, SI-05)

## What Lean proves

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

[Family.stable](SpecializationCases.lean) proves the result for the actual
translator on replayed writes for Nat/Int, Bool/Int, Seq and Set pairs.
`Family.production` reduces the real checker obligations for each pair to
four orders, the two singletons and both permutations. The guards inspect
allocation, signature, recording and translation in those orders and two
repeated orders per pair. These executions do **not** discharge the general
checker contract in Lean. In particular, they do not prove equality of
entire checker states or syntax trees. Unrestricted generic bodies,
user-defined layouts and a proof of whole-model elaboration remain open.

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

On the delivery host, `just experimental-specialization-plan` takes a
fresh absolute directory under `/private/tmp`, then an optional starting
seed and additional family count. Save its standard output as a script
and run it separately with Bash so each guard runs directly. The script
builds the two single-crate Rust targets with the shared guarded Cargo
cache, copies the binaries, runs `just fuzz-test`, prepares the matrix,
and compiles the Lean imports from source into a fresh library. Each
driver runs in its own directory. `just experimental-specialization-check`
can repeat the comparison on the output's `matrix` directory.

Gate uses `just experimental-specialization-hosted` in the verdicts job
with prebuilt pipeline imports and release binaries. Nightly fuzzing adds
16 generated families. Failure artifacts contain source programs,
exported input graphs and observations.
