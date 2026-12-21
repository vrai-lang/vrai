# Draft B1 certificate opportunities, upper-bound estimate (#606)

**Die Hard is the only named target likely to pass #608.** Both
models need deadlock-aware capture and a choice among fixed alternatives.
Neither needs a quantified action. Die Hard can use direct state updates.
The handshake calls two actions that lower to continuations.

The [27 current candidates](b1-candidates.md) are a language estimate.
Exact static B0 eligibility stays **0/294 current and 0/264 historical**.
This analysis counts current identities only. No new certificate was
observed in the [route cross-check](https://github.com/vrai-lang/vrai/actions/runs/50717534013).

| Restrictions retained after adding the relevant language and proof support | Maximum additional identities | Ordinary Rust targets |
| --- | ---: | --- |
| Measured capture rules and #608 | 2 | 2 safety |
| Admit enabled deadlock checks, retain the explicit `expect` exclusion and #608 | 4 | 3 safety, 1 violation |
| Also support `expect`, retain #608 | 7 | 3 safety, 4 violations |
| Also resolve continuation order, keep today's loader | 21 | 10 safety, 11 violations |

The rows are cumulative ceilings. The last row starts from 27, sets
aside four load failures with no Rust verdict, then excludes both
`lost_update` models. Those two already earned certificates in the
[hosted strict baseline](https://github.com/vrai-lang/vrai/actions/runs/50699699271).
Restoring them matters for regressions but adds zero coverage against
that baseline. The later #608 check refused both. In particular,
`three_rms` counts as a potential gain relative to the hosted baseline
despite its separate [#553 acceptance](https://github.com/vrai-lang/vrai/issues/553).
Excluding that earlier success as well would reduce 21 to **20**.

## Smallest combinations visible in this cohort

The tables group identities by the additional operations they need.
Assume a common implementation of the selected record operations,
guards, control flow, comparisons, arithmetic with faithful failure
behavior, and checked evidence bound to the original requests and IR.
Safety requires a complete cover and all obligations. A violation
requires replay to the failing request. Count an identity only once,
when the entire combination is present. The groupings describe
necessary work visible in these sources, without claiming a unique
minimal implementation or sufficient proof resources.

**With #608 retained**, Boolean state and fixed choice alone yield
zero. Each of the following additions addresses one distinct target.
The capture changes preserve the original model settings.

| Target | Additional requirements together | New safety | New violation |
| --- | --- | ---: | ---: |
| **`die_hard`** | Deadlock-aware capture, six inline alternatives, bounded Int fields, local bindings, pure `min` with `if`, addition and subtraction | 0 | 1 |
| `wrapped` | BitVec value decoding, fixed widths, wrapping addition, guarded conversion and range arithmetic | 1 | 0 |
| `exact_rational_sum` | Rational decoding and exact arithmetic, Int steps, rounded f32 addition, capped f16 doubling and finiteness, both invariants | 1 | 0 |
| `f32_accumulation_drift` | Same mixed transition, f32 equality and explicit `expect` support | 0 | 1 |
| `f16_overflow_nan` | Rational and f32 initial values, Int steps, unclamped f16 overflow, subtraction with infinities, NaN and finiteness, `expect` | 0 | 1 |
| `supermajority_intersects` | Deadlock-aware capture, finite Node sets, subset enumeration, intersection and difference, cardinality conversion and exact rational thresholds | 1 | 0 |
| `half_quorum_splits` | Same quorum operations with the inclusive half threshold and `expect` | 0 | 1 |

Thus the full mixed numeric combination reaches at most **3**, and
the full quorum combination **2**. Enabling deadlock capture alone
does not supply a certificate. For [Die Hard](b1-dependencies.md#die_hard-die_hard),
the concrete replay target is `State::not_solved` at `big == 4`.
For the [handshake](b1-dependencies.md#two_phase_handshake-mc), add
a sound continuation-order resolution, two guarded calls, Int arithmetic
modulo two and membership in `{0, 1}`. The four-state cover must
establish the invariant and enabledness. The named pair therefore
offers **1** possible gain with containment and **2** after resolution.
The [deadlock branch's handshake control](https://github.com/vrai-lang/vrai/blob/a4f723405d01e7d289e1997a55238dc1d597bac9/docs/research/f0029-rust-capture.md#L61-L80)
requires exit 15 even with deadlock capture enabled.

**After a sound resolution of #608**, the following disjoint groups
could add at most **14 more**. Each includes the action choices,
enumeration and capture requirements in the identity table below.
The two-model groups with an `expect` row can reach only the other
model while the exclusion remains.

| Entry | Additional semantic requirements | New safety | New violation |
| --- | --- | ---: | ---: |
| **`two_phase_handshake`** | Guarded modulo updates and finite membership as above | 1 | 0 |
| `token_bucket_rational` | Rational decoding, constants, refill, cap and guarded debits | 1 | 1 |
| `fee_split_rational` | Rational arithmetic, Int conversion and floor | 0 | 1 |
| `tcommit` | RM atoms, enum maps, guarded updates and quantified consistency over pairs | 1 | 0 |
| `wait_for_deadlock` | Tx maps, relations, transitive closure, reachability and quantified checks | 1 | 1 |
| `hanoi` | Range domains, map of disk sets, guarded minimum, set and map updates | 0 | 2 |
| `least_circular_substring` | Recursive sequence generation and comparison, enum control, indexed maps, quantified shifts | 2 | 0 |
| `key_value_store` | Transaction domains, nested maps, sets, snapshots and quantified predicates | 1 | 0 |
| `missionaries_and_cannibals` | Bank enum, person sets, map updates, subset and cardinality checks | 0 | 1 |
| `spanning` | Optional parents, maps, pair sets, matching and quantified predicates | 0 | 1 |
| `lost_update` | Proc atoms, register and program-counter maps, quantified completion | 0 | 0 |

Resource limits may reduce these estimates. Ordinary Rust reports
3,409,605 states for the key-value store and 1,007,232 for the medium
substring model. The four pipeline inputs remain unscored even when
continuation order is resolved. Generic functions with sequence operations and
struct patterns with validation logic need loader support first.

## Numeric and decoder gaps

The [packet model](b1-dependencies.md#packet_sequence-wrapped) has
one `field-other` blocker covering three different obligations.

1. **Fixed widths.** Preserve the unsigned `u8` byte and `u64` stream,
   including the literal 18446744073709551615 and its equality test.
   The counter has a separate bounded Int domain `0..=2`.
2. **Wrapping.** `wrapping_add(1)` takes the byte from 254 to 255 to
   zero modulo 256. The guarded counter increment is ordinary addition.
3. **Conversions.** In the else branch of `header_ok`, `sent.to_u8()`
   sees only zero or one. Prove the conversion and ordinary
   `254 + sent.to_u8()` in range. The other branch tests zero directly.

The [selector](https://github.com/vrai-lang/vrai/blob/cd26ecc945029b9f5f5d86f511768581bd6c6051/formal/experimental/f0029/B0V1Select.lean#L11-L25)
decodes before selection. The route run records three decoder
divergences at exit 150, two current and one historical.
`wrapped` in both snapshots reports **`unsupported value BitVec`** in the
[value decoder](https://github.com/vrai-lang/vrai/blob/cd26ecc945029b9f5f5d86f511768581bd6c6051/formal/SpockIR/SpockIR/ValueJson.lean#L11-L27).
The current `exact_rational_sum` reports **`unknown Type Rational`** in the
[type decoder](https://github.com/vrai-lang/vrai/blob/cd26ecc945029b9f5f5d86f511768581bd6c6051/formal/SpockIR/SpockIR/Json.lean#L63-L76).
All three rows have `cli_past_continuation_gate = false`. The
[route harness](https://github.com/vrai-lang/vrai/blob/93cf495066d3af0b5e9092e8f546f1eb1232b4c0/ci/experimental/b0-compare/route_check.py#L117-L126)
looks for markers in outer stderr. The selector errors in `cli_detail`
show that verification ran after the Rust order check. Only the two
current rows contribute to this estimate.

Other rational uses need review after earlier gates clear. Decoder
support alone supplies no arithmetic or replay proof.

## Per-identity checks

The [capture filter](https://github.com/vrai-lang/vrai/blob/cd26ecc945029b9f5f5d86f511768581bd6c6051/spock/crates/spock/src/certified_strict/search/input.rs#L150-L170)
runs [before the order check and verifier](https://github.com/vrai-lang/vrai/blob/cd26ecc945029b9f5f5d86f511768581bd6c6051/spock/crates/spock/src/certified_strict/search.rs#L65-L94).
The first stop is observed. For capture refusals, the table identifies
the excluded settings from source. `expect` is harmless for the
producer's language estimate but still excludes strict capture here.

The table applies the containment candidate used by the route run.
It makes no assumption about deployment on main. The [#608 gate](https://github.com/vrai-lang/vrai/blob/cd26ecc945029b9f5f5d86f511768581bd6c6051/spock/crates/spock/src/certified_strict/order.rs#L6-L14)
checks every action in the executed IR for `Step::Bind`. Even a
[tail action call](https://github.com/vrai-lang/vrai/blob/cd26ecc945029b9f5f5d86f511768581bd6c6051/spock/crates/spock_types/src/lower.rs#L7015-L7044)
binds its result. A pure function call or inline choice alone does
not. **Yes** means observed exit 15 (5), **No** means the verifier
ran (2). **Likely yes** (11) and **Likely no** (5) infer behavior
from source after capture expands. **Unknown** (4) means loading
failed before an IR decision. Their calls would bind under unchanged
lowering. Only the executed IR determines eligibility.

Fixed arms count syntactic alternatives per choice site. Enumeration
means an action binds a value from a domain in init or next, including
called actions. Predicate quantifiers, comprehensions, sequence folds
and set membership are separate. Of 27 identities, **6** have only
fixed alternatives, **6** only enumeration, **11** both and **4**
neither. In particular, the producer's `body-quantifier` can describe
a fixed choice with no domain traversal. For example, both generic
pipeline models use sequence map, universal testing and fold, but
neither action draws a value from a domain.

| Entry | Model | Rust | First CLI stop | Would #608 refuse? Why? | Fixed arms | Enumerated action domain |
| --- | --- | --- | --- | --- | ---: | --- |
| `specs/packet_sequence.spock` | `wrapped` | safe | Decoder, BitVec | No, direct send | 0 | None |
| `examples/fp_drift_vs_rational.spock` | `exact_rational_sum` | safe | Decoder, Rational | No, direct update | 0 | None |
| `examples/fp_drift_vs_rational.spock` | `f16_overflow_nan` | violation | Capture, `expect` | Likely no, direct doubling | 0 | None |
| `examples/fp_drift_vs_rational.spock` | `f32_accumulation_drift` | violation | Capture, `expect` | Likely no, direct update | 0 | None |
| `examples/token_bucket_rational.spock` | `bounded_bucket` | safe | #608 | Yes, tick_capped | 3 | None |
| `examples/token_bucket_rational.spock` | `uncapped_burst` | violation | Capture, `expect` | Likely yes, tick_uncapped | 3 | None |
| `specs/die_hard.spock` | `die_hard` | violation | Capture, deadlock | Likely no, inline pours and pure min | 6 | None |
| `specs/two_phase_handshake.spock` | `mc` | safe | Capture, deadlock | Likely yes, producer_step and consumer_step | 2 | None |
| `examples/generic_pipeline.spock` | `calibrated_batch` | Missing | Load, generic functions | Unknown, calibrate_clamped | 2 | None |
| `examples/generic_pipeline.spock` | `unclipped_gain` | Missing | Load, generic functions | Unknown, calibrate_raw | 2 | None |
| `specs/lost_update.spock` | `one_proc` | safe | #608 | Yes, read and write | 2 | Proc |
| `specs/lost_update.spock` | `two_procs` | violation | #608 | Yes, read and write | 2 | Proc |
| `examples/fee_split_rational.spock` | `rounding_dust` | violation | Capture, `expect` | Likely yes, deposit_truncated | 0 | Amount in {10, 25, 100} |
| `examples/quorum_rational.spock` | `half_quorum_splits` | violation | Capture, deadlock + `expect` | Likely no, direct set updates | 0 | Byzantine subset, two quorum subsets |
| `examples/quorum_rational.spock` | `supermajority_intersects` | safe | Capture, deadlock | Likely no, direct set updates | 0 | Byzantine subset, two quorum subsets |
| `specs/tcommit.spock` | `three_rms` | safe | #608 | Yes, prepare and decide | 2 then 2 in decide | RM |
| `examples/order_pipeline.spock` | `unchecked_discount` | Missing | Load, struct patterns | Unknown, checkout_unchecked | 2 | Discount in 1..=3 |
| `examples/order_pipeline.spock` | `validated_orders` | Missing | Load, struct patterns | Unknown, checkout_validated | 2 | Discount in 1..=3 |
| `examples/wait_for_deadlock.spock` | `ordered_locks` | safe | #608 | Yes, request_ordered | 3 | Tx × locks 1..=2 |
| `examples/wait_for_deadlock.spock` | `unordered_locks` | violation | Capture, `expect` | Likely yes, request_unordered | 3 | Tx × locks 1..=2 |
| `specs/least_circular_substring.spock` | `medium` | safe | Capture, deadlock | Likely yes, l3 and other labels | 13 | Length and strings at init |
| `specs/least_circular_substring.spock` | `small` | safe | Capture, deadlock | Likely yes, l3 and other labels | 13 | Length and strings at init |
| `specs/hanoi.spock` | `five_disks` | violation | Capture, deadlock | Likely yes, move_disk | 0 | Tower pairs |
| `specs/hanoi.spock` | `three_disks` | violation | Capture, deadlock | Likely yes, move_disk | 0 | Tower pairs |
| `specs/key_value_store.spock` | `small` | safe | Capture, deadlock | Likely yes, open_tx and updates | 2 then 5 | TxId, active transactions, keys and values |
| `specs/missionaries_and_cannibals.spock` | `three_each` | violation | Capture, deadlock | Likely yes, cross | 0 | Subsets of current bank |
| `specs/spanning.spock` | `mc` | violation | Capture, deadlock | Likely yes, update, send and parent | 3 in else | Proc pairs and send destination |

## Evidence and limits

* [Census 50717564574](frozen/50717564574/inventory.json) used
  [producer 93cf49506](https://github.com/vrai-lang/vrai/tree/93cf495066d3af0b5e9092e8f546f1eb1232b4c0/ci/experimental/b0-compare).
  Select current rows with `b1-language-surface` true in the order of
  the [blocker table](b1-candidates.md). Entry names are relative to
  [the frozen spock tree](https://github.com/vrai-lang/vrai/tree/f43eaed74f3820f9f85fc8a578dba2cc03ef6a4c/spock).
  This manual analysis leaves all catalog decisions intact. Blocker
  completeness is relative to that catalog.
* [Route run 50717534013](https://github.com/vrai-lang/vrai/actions/runs/50717534013)
  at the same producer used CLI revision `cd26ecc945029b9f5f5d86f511768581bd6c6051`.
  The artifact `route-crosscheck-50717534013` contains
  `route-crosscheck.json` with SHA-256
  `4490e46010dfb69d3303b15a4a20a701bd1ba583dd6ce8abc2adfed275958a59`.
  All 558 rows match the census on snapshot, entry, model, recorded
  revision, recorded source digest and static eligibility. The
  [route harness can reuse an unchecked extraction](https://github.com/vrai-lang/vrai/blob/93cf495066d3af0b5e9092e8f546f1eb1232b4c0/ci/experimental/b0-compare/route_check.py#L47-L54)
  and [copies inventory digests](https://github.com/vrai-lang/vrai/blob/93cf495066d3af0b5e9092e8f546f1eb1232b4c0/ci/experimental/b0-compare/route_check.py#L165-L172).
  The match establishes metadata consistency only. Treat route results
  as provisional until a rerun verifies the executed source bytes.
  All 27 diagnostic routes say `recording`.
  The first stops use CLI exit, reason and detail. The 16 capture
  exclusions, four load failures and two decoder failures all exit 150.
* [Strict run 50699699271](https://github.com/vrai-lang/vrai/actions/runs/50699699271)
  supplies the earlier comparison and ordinary Rust targets. Its
  `reports/current.json` has SHA-256
  `a0035ce10fb1cd38fe1c0d3ab470f084a30cf8b26e9abb6eb8704ca0c9603649`.
  Match each entry and model at the same revision and source digest.
  Rust reported 11 safe, 12 violations and four missing verdicts.
  Strict reported 16 unsupported, five evidence failures, four load
  failures and the two certificates above. The two hosted runs used
  different installations. Their results are separate observations.
