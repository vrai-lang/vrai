# Spock counts an extra tick after a handler returns twice

At `0a90d650c4977e3dedd6ce75d6fada2e20d50f3a`, Spock's exact CPU search
reports an impossible invariant violation. A choice inside a bound operation
lets one result overwrite a local that the next result should see unchanged.
This explains the 41 states in the handler control where the experimental
Lean evaluator finds 32.

## Two reachable states

Run the `reproduce` recipe here with an absolute path to the Spock binary
built by the frontend CLI's `build` recipe. It checks [twice.spock](twice.spock)
and temporary variants with `--exact --no-cache`. The recipe prints the
distinct count at termination and the last state of any counterexample.

The only enabled step has three operations.

1. Tick `clock` from 0 to 1 and bind that result to `c`.
2. Run `other.idle()`. Both choices return the same unchanged `other`.
3. Tick `c` once. Set `done`, which disables the step.

In field order `(other.n, clock.n, done)`, the initial state is
`(0, 0, false)` and both paths lead to `(0, 2, true)`. Spock also emits
`(0, 3, true)` in that single step, refuting `clock.n <= 2`. There is no
third tick in either path.

| Variant | Spock outcome | Distinct states seen | Final clock in trace |
| --- | --- | ---: | ---: |
| Two results | invariant violation | 3 | 3 |
| One result | ok | 2 | |
| Three results | invariant violation | 3 | 3 |
| Two identical explicit arms | invariant violation | 3 | 3 |
| Singleton choice inside each tick | ok | 2 | |
| Negative control, require `clock.n < 2` | invariant violation | 2 | 2 |

The negative control fails on the first real successor. Only the extra
successor breaks the original bound.

## Why the local changes

[Spock's compiler](../../../spock/crates/spock_engine/src/compile.rs)
uses `place_mode` to store an operation's result directly in the next
state. It requires `yields_once` for the operation and at most one use
of its result according to `handle_uses`. Here the first tick qualifies.
The last tick consumes `c` from that same next-state field.

`handle_uses` counts repeated uses under a direct `Step::OneOf`, but its
`Step::Bind` arm adds the argument uses and counts the continuation once.
The bound operation on **another field** can yield multiple times. Each
yield runs the continuation. The first pass overwrites the saved 1 with
2, so the second pass reads 2 and writes 3. Placing a singleton choice
inside `tick` preserves its semantics and prevents `yields_once` from
authorizing the in-place write. This restores the two expected states.

A repair needs to preserve live handler values across every result of a
bound call. A regression should compare the reachable states for one and
multiple identical yields and still refute the stricter bound.

## Original discrepancy

In the [handler controls](../../../formal/experimental/f0/frontend/v11/controls/handle/run.py),
“the second operation chooses from a type” wraps `Slot.send` in an unused
`any q: Id`. In `stamp`, `c` from `clock.now()` is live across `send` and
then consumed by `c.tick()`. With only `stamp` enabled Spock finds 6
states instead of 3. With all actions it finds 41 instead of 32.
Putting the result of `now` inside a singleton choice restores 32 in Spock,
even with the two choices in `send` unchanged.

A diagnostic run of `explore` on the normalized Lean program closes at
32 states for that control and 2 for the small example. It finds the
negative control's failure in two states. Both typed examples fail the
separate compiled commit check, so these observations give no certificate.
The explicit-arms variant passes that check and still shows the engine
discrepancy. This report changes neither implementation.
