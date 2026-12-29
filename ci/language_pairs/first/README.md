# Language pair diagnostics, effect handlers through inclusive ranges

These are the first 45 [catalog](../../language_coverage/catalog.tsv) rows left
after removing exclusions and registered pairs at `b56e66fbb1`. Each entry
file starts with its ID. Run `just probe` here on a Linux proof runner, or
give it one or more IDs, for example `just probe Given.Type Builtin.RangeSet`.
The probe runs both matrix dumper profiles and compares ordinary Spock with
the experimental source checker under the matrix flags and limits. It leaves
the registered cases, evidence and snapshot alone. These are diagnostic
examples only, with no coverage or proof credit. The
[matrix](../../language_coverage/expansion.py) measures six of these fixtures by
itself, and its own fixtures for the seven import forms.

Each `_bad` model keeps the duty from `_ok`. Most change a toggle between
0 and 1 into a jump from 0 to 2. For example, the [inclusive range](inclusive.spock)
must contain its endpoint 1 and exclude 2. The [effect](operation.spock)
stores its input on the first step and doubles the old value on the next.
The [interface](interface.spock) uses a local non-generic effect, which
[Spock lifts to Item.Interface](../../../spock/crates/spock_types/src/effects/traits.rs#L65).

Run `just probe TraitKeyword.Trait` to check [a pure trait method](trait_call.spock).
The toggle reaches 0 and 1, so adding one keeps the result at most 2. The
jump reaches 2 and `lift` returns 3. The probe requires a full proof on the
toggle and a refutation of `State::safe` at invariant slot 0 on the jump.

Run `just probe effect-handler function-constant` to check two reader fixes.
The [handler](handler.spock) reads 1 with `One` and 2 with `Two`. The
[function constant](function_const.spock) tests `n < 2` after a toggle or a
jump. Both pairs require `verified-full` on the good model and a replayed
refutation of `State::safe` at slot 0 on the bad one.

The [constrained recurrence](admitted.spock) fails on a path that stays at
2 only when the constraint admits it. A plain `always(State::small)` would
be an invariant checked even at the excluded successor. The
[constrained refinement](limited_ref.spock) fails on the step from 1 to 2.
The [bound fairness](bound.spock) control removes the instance that forces
a visit to 2. The [branch deadline](branch.spock) keeps 2 reachable but
takes two steps instead of one.

`just probe pure-trait-law` checks the generated [law models](law.spock)
`law_ok_laws` and `law_bad_laws`. Both dumpers must lower both models.
Flipping the join result breaks `Laws::Join_idem_Bool` at the initial input
`false`. The experimental refutation must name slot 0 in one state.
The written models alone only check the assumption `defined`.

The generic data rows below record the original refusals. The current
`just probe generic-impl generic-struct generic-variant` requires full
verification of all three toggles and refutation at invariant slot 0 for
all three jumps.

## Reproductions at the base revision

Each ID below selects the smallest pair in its file with `just probe ID`.
The ordinary command exits 150 on the following requests. The experimental
command reports the engine refusal and exits 15 on both sides. Neither
side supplies a checked counterexample.

| ID | Source and first blocker |
|---|---|
| ExprKind.Hole | [A comparison with `_`](hole.spock) uses a trace wildcard as a value. |
| if-without-else | [A Boolean return](no_else.spock) needs an else branch. |
| flag.experimental-action-guards | [A guarded match arm](guard_match.spock) is unsupported in actions in both builds. |
| flag.experimental-predicate-patterns | [A destructured predicate](pattern.spock) is unsupported in both builds. |
| CarrierPath.Field | [One ghost counter](field.spock) reaches 1 only when the cap permits it. This command does not check covers goals. |
| CarrierPath.Keyed | [One keyed counter](keyed.spock) has the same limit on covers goals. |
| setting.covers | [A second goal](ladder.spock) needs the counter to reach 2 after 1. Covers goals are refused. |
| deadline.fair | [A one-step deadline](deadline.spock) hits the restriction on ordinary branching operators with model fairness. |
| past.fair | [A past predicate](history.spock) requires restricting prefixes to fair extensions. |
| symmetry.property | [Recurrence over a symmetric set](symmetric.spock) hits the engine restriction on liveness under symmetry. |

`ExprKind.Hole` and `PathStep.Component` also exercise the actual trace
syntax against [component_ok](component.spock). The ordinary trace reader
matches the partial tuple and the `n.1` path. Each inconsistent observation
diverges on line 2 (exit 14). Only the trace uses the component **path**.
The model reads a tuple component. The experimental source command receives
no trace.

At the base revision ordinary Spock exited 0 and 1 with the expected named
failure. The experimental command returned `unverified` on both sides.

| ID | Source and reader diagnostic |
|---|---|
| generic-impl | [A generic accessor](generic_method.spock) stops at its receiver, “gap: expression at 327”. |
| generic-struct | [A generic literal](generic_record.spock) gives “gap: expression at 292”. |
| generic-variant | [A typed local](generic_sum.spock) gives “gap: type at 306”. |

The default dumper also rejects generic functions and ghost fields. The
matrix build admits both. The action guard and predicate pattern flags
remain off under the common policy.

## Judge failures

The probe checks the ordinary outcome and the experimental failure,
scope, replay and audit before calling the existing
[corpus judge](../../../formal/experimental/f0/frontend/cli/corpus.py).
Every attempt must belong to the requested model and receipt. The final
attempt must replay and audit the reported verdict, even after a retry.
It reports all judge rejections and exits unsuccessfully if any occur.
Two commands isolate the failures seen on Boat.

- `just probe local-function` exercises [a captured local function](local_fn.spock).
  The two CLI verdicts agree on each model. The judge rejects both results
  with “a part that says nothing” because `generics` has empty `copies` and `idle`.
- `just probe refinement.fair` removes implementation fairness from
  [a stuttering implementation](fair_ref.spock). The target still requires
  finishing. Both CLIs find the one-state counterexample. The judge rejects
  `fairnessFalse` at position 2, index 0, clause 0 with “no such failure”.
