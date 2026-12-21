# Draft B1 dependency closures for five current models

The handshake and water jug models each have six semantic blocker kinds
and use the default deadlock check. The packet model has three kinds,
including one that covers both byte wrap and a 64-bit stream identifier.
The two numeric models share a file and the same six semantic blocker
kinds. They exercise different operations.

| Selection | Entry and model | Semantic kinds | Deadlock | Check of interest |
| --- | --- | ---: | --- | --- |
| Named | [two_phase_handshake · mc](#two_phase_handshake-mc) | 6 | Default on | Two guarded transitions and set membership |
| Named | [die_hard · die_hard](#die_hard-die_hard) | 6 | Default on | Six alternatives, bounded jugs and a free helper |
| Rank 1 | [packet_sequence · wrapped](#packet_sequence-wrapped) | 3 | Off | Byte wrap and preservation of a 64-bit value |
| Rank 2 | [fp_drift_vs_rational · exact_rational_sum](#fp_drift_vs_rational-exact_rational_sum) | 6 | Off | Exact sum and finite half-precision gain |
| Rank 3 | [fp_drift_vs_rational · f16_overflow_nan](#fp_drift_vs_rational-f16_overflow_nan) | 6 | Off | Unclamped gain and an expected invariant failure |

## Scope and evidence

The ranks use the [27-identity draft table](b1-candidates.md), sorting
by distinct semantic blocker kinds, then entry and model. The two numeric
models count separately. These are static dependencies of the current
snapshot, with no new certification claims or changes to coverage.

* **Files and specs.** Each linked entry is its entire transitive file
  graph. All five have zero imports, no base model, no named `spec`
  declaration or `spec` binding, and no model-level constant or type
  assignments. Each uses its own file's `State::init`. The model settings
  below list all requested invariants in order. None requests assumptions,
  step properties, temporal properties, refinement or a termination check.
* **Fairness.** All five omit `fairness`. None of their exact
  `(entry, model, source_sha256)` keys appears in the
  [current strict-admission fairness data](https://github.com/vrai-lang/vrai/blob/93cf495066d3af0b5e9092e8f546f1eb1232b4c0/ci/experimental/b0-compare/census_fairness.py).
  The [model defaults](https://github.com/vrai-lang/vrai/blob/f43eaed74f3820f9f85fc8a578dba2cc03ef6a4c/spock/docs/rfds/RFD0001-spock-language.md#L404-L412)
  enable deadlock checking when omitted.
* **Blockers.** The lists reproduce every emitted identifier from
  [hosted run 50717564574](frozen/50717564574/inventory.json).
  Only `setting-expect` is harmless among the listed kinds. The
  [producer](https://github.com/vrai-lang/vrai/blob/93cf495066d3af0b5e9092e8f546f1eb1232b4c0/ci/experimental/b0-compare/census.py#L182-L274)
  scans the file, including unused methods. The dependency descriptions
  follow the selected actions and predicates. A blocker count alone
  cannot determine implementation cost.

## two_phase_handshake mc

[Single entry `specs/two_phase_handshake.spock`](https://github.com/vrai-lang/vrai/blob/f43eaed74f3820f9f85fc8a578dba2cc03ef6a4c/spock/specs/two_phase_handshake.spock#L8-L42)

- **Settings** `init = State::init`, `next = State::next`,
  `invariants = [State::inv]`. Deadlock defaults on. No fairness or `expect` setting.
- **Closure** `State` has three `Int` fields, `p`, `c` and `x`, initially
  zero. `next` uses `any` to call `producer_step` when `p == c` or
  `consumer_step` when `p != c`. Each requires its guard and increments
  its own bit modulo two, preserving the other bit and `x`. `inv` checks
  both bits for membership in `{0, 1}`. The source comment about
  `Alternate.tla` adds no import or refinement request.
- **Blockers** `body-arithmetic-or-compare`, `body-collection-op`, `body-control`, `body-quantifier`, `field-int`, `setting-deadlock-checking`.

## die_hard die_hard

[Single entry `specs/die_hard.spock`](https://github.com/vrai-lang/vrai/blob/f43eaed74f3820f9f85fc8a578dba2cc03ef6a4c/spock/specs/die_hard.spock#L5-L46)

- **Settings** `init = State::init`, `next = State::next`,
  `invariants = [State::not_solved]`. Deadlock defaults on. No fairness or `expect` setting.
- **Closure** `State` starts with empty jugs, `big: 0..=5` and
  `small: 0..=3`. `next` uses `any` over filling or emptying either jug
  and pouring in either direction. Both pours call the file's free
  `min(Int, Int)` function, which compares its arguments and selects
  the smaller. Local bindings and subtraction compute the remainder.
  `not_solved` checks `big != 4`. Reaching four gallons violates the
  requested invariant.
- **Blockers** `body-arithmetic-or-compare`, `body-control`, `body-quantifier`, `field-other`, `item-free-fn`, `setting-deadlock-checking`.

## packet_sequence wrapped

[Single entry `specs/packet_sequence.spock`](https://github.com/vrai-lang/vrai/blob/f43eaed74f3820f9f85fc8a578dba2cc03ef6a4c/spock/specs/packet_sequence.spock#L2-L34)

- **Settings** `init = State::init`, `next = State::send`,
  `invariants = [State::header_ok]`, `deadlock = false`. No fairness or `expect` setting.
- **Closure** `State` starts with `number: u8` at 254, `sent: 0..=2`
  at zero and `stream: u64` at 18446744073709551615. `send` requires
  `sent < 2`, uses `wrapping_add(1)` on the byte, increments `sent`
  and preserves `stream`. `header_ok` checks the full stream value and
  compares the byte with zero after two sends or `254 + sent.to_u8()`
  otherwise. The derived model `no_reuse` alone adds `never_zero`.
- **Blockers** `body-arithmetic-or-compare`, `body-control`, `field-other`.

## fp_drift_vs_rational exact_rational_sum

[Single entry `examples/fp_drift_vs_rational.spock`](https://github.com/vrai-lang/vrai/blob/f43eaed74f3820f9f85fc8a578dba2cc03ef6a4c/spock/examples/fp_drift_vs_rational.spock#L5-L66)

- **Settings** `init = State::init`, `next = State::step_both`,
  `invariants = [State::rational_reaches_exact_one, State::f16_stays_finite]`,
  `deadlock = false`. No fairness or `expect` setting.
- **Closure** `State` initializes `rat_sum: Rational`, `fp_sum: f32`
  and `steps: Int` to zero, and `gain_f16: f16` to 16. While `steps < 10`,
  `step_both` adds one tenth in both representations, doubles the gain
  below 1024, holds it otherwise and increments the counter. The first
  predicate requires the rational sum to equal one at step ten. The second
  rejects NaN and infinity. The transition updates the single-precision
  sum even though this model omits `f32_reaches_exact_one`.
- **Blockers** `body-arithmetic-or-compare`, `body-control`, `body-disjunction-or-implication`, `field-enum-or-named`, `field-int`, `field-other`.

## fp_drift_vs_rational f16_overflow_nan

[Single entry `examples/fp_drift_vs_rational.spock`](https://github.com/vrai-lang/vrai/blob/f43eaed74f3820f9f85fc8a578dba2cc03ef6a4c/spock/examples/fp_drift_vs_rational.spock#L5-L82)

- **Settings** `init = State::init`, `next = State::step_unclamped_f16`,
  `invariants = [State::f16_stays_finite]`, `deadlock = false`,
  `expect = invariant(State::f16_stays_finite)`. No fairness setting.
- **Closure** The same `State` initializes the `Rational` and `f32`
  sums and the `Int` counter to zero, and the `f16` gain to 16.
  `step_unclamped_f16` requires `steps < 14`, doubles the gain, computes
  `doubled - doubled`, selects the doubled value below step 12 and the
  difference thereafter, and increments the counter. Both sums carry
  through unchanged. `f16_stays_finite` rejects NaN and infinity. The
  disjunction blocker comes from other predicates in the same file.
- **Blockers** `body-arithmetic-or-compare`, `body-control`, `body-disjunction-or-implication`, `field-enum-or-named`, `field-int`, `field-other`, `setting-expect` (harmless).
