# Paired settings, temporal requests and types

[Pairs](pairs.tsv) follows [catalog order](../../language_coverage/catalog.tsv).
These were unregistered rows 91 through 136 at
[b56e66f](https://github.com/vrai-lang/vrai/tree/b56e66fbb1a05b1d06d1546c97c6234c499b1b3c).
This is a diagnostic suite for the [experimental reader](../../../docs/F0019-surface-semantics.md).
It supplies no matrix, corpus or proof credit.

Run `just probe` here with the [matrix prerequisites](../../language_coverage/README.md#evidence).
Pass one or more IDs to isolate a pair, for example `just probe Temporal.Step`.
The recipe writes both lowering results, ordinary reports, experimental responses
and replay attempts to `observations.jsonl`, replacing the previous run.
The abstract pair also needs Z3 for ordinary Spock.
Only the entry and model vary between calls. The table supplies test expectations
to the probe, never inputs to either checker. Its last two columns list omitted
settings on responses with receipts. A dash means no expected omissions.
A successful probe can reproduce a refusal or projection.

Each stem names an `_ok` and a `_bad` model. They refer to the source duty,
even if the engine refuses it. Read the raw outcome before the process exit.
For example, in [expectations.spock](expectations.spock), the toggle satisfies
`small` but fails the expectation of a violation. The jump reaches 2, breaks
`small` and matches the expectation. Both exit codes reverse with `expect = ok`.

## Experimental trace declarations

Run `just trace-controls` for the [declaration checks](trace_controls.py).
The [sibling fixture](trace_controls.spock) mirrors the transitions in
[trace.spock](trace.spock), whose bytes are pinned for `setting.hidden`.
An absent list and an empty list assign different owners. With `inputs = []`
the system owns every visible step. With `environment = []` it owns every
hidden step. Declaring `environment` requires `inputs`.

The checks compare ordered declarations and owners in the answer and receipt
on both sides of the `small` invariant. Changing `DELTA` to 2 breaks `small`.
Swapping the decoder changes its binding even though `next` never calls
`reverse`. A separate malformed decoder takes a second step from the original
`self`. The audit must reject stale names and reordered lists.

These are [declarations only](../../../docs/F0030-proof-direction.md#experimental-trace-declarations).
They establish no trace conformance, quiescence or fault freedom.

## Reproductions at the base revision

| Pair | Smallest distinguishing change | Observed boundary |
|---|---|---|
| [expect.empty_init](expectations.spock) | Change only `init` to the action guarded by `require false`. | Ordinary Spock matches the expected `empty_init` error. The experimental result is `unverified` with “no initial state was generated”. |
| [setting.assumptions](assumptions.spock) | Bind `N = 0` with `positive` required before initialization. | Ordinary Spock reports a failed assumption. The reader stops at “assumption 0 is false”. Remove the state machine and the same assumption gets a stateless refutation in `alone_bad`. |
| [setting.view](duties.spock) | Add `view = State::key` to a toggle with the `small` invariant. | Both dump profiles lower it. Even the injective key `n + 1` gets “spock check doesn't check views on the full state graph”. |
| [TypeDefKind.Abstract](abstract.spock) | Leave `type Seat;` unbound when quantifying over seats. | Ordinary Spock with Z3 proves replacement and fails preservation after adding a second seat. Both dumpers and the experimental route require atoms for `Seat`. [atoms.spock](atoms.spock) supplies the concrete two-seat control. |
| [Temporal.Step](two_state.spock) | Replace the toggle with a jump from 0 to 2. | Ordinary Spock reports a step property failure. The experimental result omits the temporal property on both sides. Compare the explicit step property in [duties.spock](duties.spock). |
| [BranchOp.PossiblyFair and bounded.possibly_fair](continuation.spock) | Park at 1 instead of taking the enabled exit to 2. | Both reach 1 in one step. Only one path has a fair continuation. Ordinary Spock distinguishes them. The experimental projection omits fairness and the property in both forms. |

For `empty_ok`, `success_ok` and `success_bad`, the CLI also emits an
`omissions` field with the test expectation. The shared corpus validator
rejects that field at this revision. The probe prints the rejection and
keeps the full response. Named expectations omit the grade in the scope
without emitting this extra field.

A projection can still check a different part of the model. The listed
`expect` forms are test grades. [Trace settings](trace.spock) name actions on
the path to the violation, but a state invariant says nothing about log replay
or who controls a step. The original checks omitted `inputs`, `environment` and
`log` where present. [ranked_ok](rank.spock) reaches 1 under weak fairness
while the experimental result omits the ranking. The jump to 2 leaves the
rank unchanged and disables the helper before the goal.

## Source form differences

* In [handler.spock](handler.spock), replacing the update in `tick` with
  `State { counter, last }` preserves the ordinary results. The reader refuses
  the full literal with “a step changes self, and init does not”.
* In [schedule.spock](schedule.spock), change the fairness projection from
  `s.n == 1` to `s.n == 0`. The bypass cycle alternates between 0 and 2.
  Ordinary Spock refutes the visit, and the experimental result omits fairness
  and the property. Using `s.n` also reproduces the omission.
* In [chances.spock](chances.spock), wrapping the draw in an action-level
  `if` in `once_only` is a lowering error. So is `any { self, self.retry() }`
  in `optional`. Spock requires a direct draw in a random arm. Both checkers
  refused those variants before deciding a probability property.
