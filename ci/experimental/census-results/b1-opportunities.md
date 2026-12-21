# Draft B1 certificate opportunities, upper-bound estimate (#606)

**Die Hard passes the #608 order check. The handshake fails it.** Both
models need deadlock-aware capture and a choice among fixed alternatives.
Neither needs a quantified action. Die Hard can use direct state updates.
The handshake has two measured action binds.

The [27 current candidates](b1-candidates.md) are a language estimate.
Exact static B0 eligibility stays **0/294 current and 0/264 historical**.
This analysis counts current identities only. No new certificate was
observed in the [route cross-check](https://github.com/vrai-lang/vrai/actions/runs/50723645764).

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
The [corrected route harness](https://github.com/vrai-lang/vrai/blob/0bebbf062a73bbb0fceee9a44dfe36e767b98a1d/ci/experimental/b0-compare/route_check.py#L130-L155)
reads the verifier error from the CLI report. All three rows have
`cli_stage = decoder-divergence` and `cli_past_continuation_gate = true`.
Only the two current rows contribute to this estimate. Clearing #608
alone provides no certificate.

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
not. The **CLI** rows show five strict refusals (exit 15) and two
cases that reached the verifier. The **IR** rows give the separate
[measured order decisions](#measured-rust-ir-for-the-16-capture-exclusions)
for all 16 inputs excluded at capture. **Unknown** means the loader
failed before an IR decision (4). The Rust column uses the earlier
ordinary baseline. The first stop comes from the hosted route run.
In this column, `eligible` means only that #608 permits the program.

Fixed arms count syntactic alternatives per choice site. Enumeration
means an action binds a value from a domain in init or next, including
called actions. Predicate quantifiers, comprehensions, sequence folds
and set membership are separate. Of 27 identities, **6** have only
fixed alternatives, **6** only enumeration, **11** both and **4**
neither. In particular, the producer's `body-quantifier` can describe
a fixed choice with no domain traversal. For example, both generic
pipeline models use sequence map, universal testing and fold, but
neither action draws a value from a domain.

| Entry | Model | Rust | First CLI stop | #608 outcome and basis | Fixed arms | Enumerated action domain |
| --- | --- | --- | --- | --- | ---: | --- |
| `specs/packet_sequence.spock` | `wrapped` | safe | Decoder, BitVec | CLI eligible, direct send | 0 | None |
| `examples/fp_drift_vs_rational.spock` | `exact_rational_sum` | safe | Decoder, Rational | CLI eligible, direct update | 0 | None |
| `examples/fp_drift_vs_rational.spock` | `f16_overflow_nan` | violation | Capture, `expect` | IR eligible, direct doubling | 0 | None |
| `examples/fp_drift_vs_rational.spock` | `f32_accumulation_drift` | violation | Capture, `expect` | IR eligible, direct update | 0 | None |
| `examples/token_bucket_rational.spock` | `bounded_bucket` | safe | #608 | CLI unsupported, tick_capped | 3 | None |
| `examples/token_bucket_rational.spock` | `uncapped_burst` | violation | Capture, `expect` | IR unsupported, tick_uncapped | 3 | None |
| `specs/die_hard.spock` | `die_hard` | violation | Capture, deadlock | IR eligible, inline pours and pure min | 6 | None |
| `specs/two_phase_handshake.spock` | `mc` | safe | Capture, deadlock | IR unsupported, producer_step and consumer_step | 2 | None |
| `examples/generic_pipeline.spock` | `calibrated_batch` | Missing | Load, generic functions | Unknown, calibrate_clamped | 2 | None |
| `examples/generic_pipeline.spock` | `unclipped_gain` | Missing | Load, generic functions | Unknown, calibrate_raw | 2 | None |
| `specs/lost_update.spock` | `one_proc` | safe | #608 | CLI unsupported, read and write | 2 | Proc |
| `specs/lost_update.spock` | `two_procs` | violation | #608 | CLI unsupported, read and write | 2 | Proc |
| `examples/fee_split_rational.spock` | `rounding_dust` | violation | Capture, `expect` | IR unsupported, deposit_truncated | 0 | Amount in {10, 25, 100} |
| `examples/quorum_rational.spock` | `half_quorum_splits` | violation | Capture, deadlock + `expect` | IR eligible, direct set updates | 0 | Byzantine subset, two quorum subsets |
| `examples/quorum_rational.spock` | `supermajority_intersects` | safe | Capture, deadlock | IR eligible, direct set updates | 0 | Byzantine subset, two quorum subsets |
| `specs/tcommit.spock` | `three_rms` | safe | #608 | CLI unsupported, prepare and decide | 2 then 2 in decide | RM |
| `examples/order_pipeline.spock` | `unchecked_discount` | Missing | Load, struct patterns | Unknown, checkout_unchecked | 2 | Discount in 1..=3 |
| `examples/order_pipeline.spock` | `validated_orders` | Missing | Load, struct patterns | Unknown, checkout_validated | 2 | Discount in 1..=3 |
| `examples/wait_for_deadlock.spock` | `ordered_locks` | safe | #608 | CLI unsupported, request_ordered | 3 | Tx × locks 1..=2 |
| `examples/wait_for_deadlock.spock` | `unordered_locks` | violation | Capture, `expect` | IR unsupported, request_unordered | 3 | Tx × locks 1..=2 |
| `specs/least_circular_substring.spock` | `medium` | safe | Capture, deadlock | IR unsupported, l3 and other labels | 13 | Length and strings at init |
| `specs/least_circular_substring.spock` | `small` | safe | Capture, deadlock | IR unsupported, l3 and other labels | 13 | Length and strings at init |
| `specs/hanoi.spock` | `five_disks` | violation | Capture, deadlock | IR unsupported, move_disk | 0 | Tower pairs |
| `specs/hanoi.spock` | `three_disks` | violation | Capture, deadlock | IR unsupported, move_disk | 0 | Tower pairs |
| `specs/key_value_store.spock` | `small` | safe | Capture, deadlock | IR unsupported, open_tx and updates | 2 then 5 | TxId, active transactions, keys and values |
| `specs/missionaries_and_cannibals.spock` | `three_each` | violation | Capture, deadlock | IR unsupported, cross | 0 | Subsets of current bank |
| `specs/spanning.spock` | `mc` | violation | Capture, deadlock | IR unsupported, update, send and parent | 3 in else | Proc pairs and send destination |

## Measured Rust IR for the 16 capture exclusions

**11 unsupported, 5 eligible under #608.** These are diagnostic
measurements of the order condition alone. The hosted strict attempts
stopped earlier at capture. The diagnostic ran ordinary Rust checks
without invoking a certification checker or issuing a certificate.

The [host-accepted #608 build](https://github.com/vrai-lang/vrai/commit/837f399fab25d62a0f03d0e942826e2db0af8589)
provided the capture-only `spock` binary (SHA-256
`317ee60e5812367158d039b22e4793d1b26533a9877865b12bf12f376cb54695`).
Its Rust lowering, IR, engine, [result capture](https://github.com/vrai-lang/vrai/blob/837f399fab25d62a0f03d0e942826e2db0af8589/spock/crates/spock/src/suite/run.rs#L332-L351)
and [order predicate](https://github.com/vrai-lang/vrai/blob/837f399fab25d62a0f03d0e942826e2db0af8589/spock/crates/spock/src/certified_strict/order.rs#L6-L14)
match the route candidate `cd26ecc94` byte for byte.

* **Source.** Each selected file came from the [current snapshot](../../baseline/snapshots/current.json)
  at `f43eaed74f3820f9f85fc8a578dba2cc03ef6a4c`, in a fresh directory
  with its original basename. Each graph contains one file. The
  inspection verified the file hash and recomputed `source_sha256` over
  the compact JSON array of `[entry, file_sha256]` pairs. The entry includes
  `specs/` or `examples/`. Models sharing a file share this digest.
* **IR.** The diagnostic used the existing [VM capture settings](https://github.com/vrai-lang/vrai/blob/837f399fab25d62a0f03d0e942826e2db0af8589/spock/crates/spock/src/certified_strict/search/input.rs#L275-L297)
  with the file's parent as root, one worker, cache disabled and
  `--max-distinct 1` for the ordinary diagnostic check. The
  `--ignore-expect` option selects raw outcome grading. Each input
  event matched the file bytes, root, entry and selected model.
  The [IR export](https://github.com/vrai-lang/vrai/blob/837f399fab25d62a0f03d0e942826e2db0af8589/spock/crates/spock/src/main.rs#L751-L768),
  VM execution program and final IR matched. The IR digest uses the
  [execution program](https://github.com/vrai-lang/vrai/blob/837f399fab25d62a0f03d0e942826e2db0af8589/spock/crates/spock/src/certified_strict/search/observe.rs#L159-L161)
  encoded as sorted compact ASCII JSON.
* **Decision.** Rust's `result.continuation` reports whether any action
  contains `Step::Bind`. The counts below include all action bodies,
  including unselected helpers. Every count agreed with that flag.
  True gives `unsupported` with reason `nested_action_continuation`.
  False gives `eligible` for the [order check](https://github.com/vrai-lang/vrai/blob/837f399fab25d62a0f03d0e942826e2db0af8589/spock/crates/spock/src/certified_strict/search/packet.rs#L88-L99)
  only. The handshake's two binds call `producer_step` and
  `consumer_step` inside `State::next`. Die Hard has none.

Repeating the 16 in reverse order reproduced the digests, bind counts
and decisions. Fifteen checks hit the state budget (exit 20).
`rounding_dust` reached a violation of `State::conserved` (exit 12).
These ordinary exits are independent of the strict CLI stops above.

| Entry | Selected model | Step::Bind count | #608 | Source SHA-256 | IR SHA-256 |
| --- | --- | ---: | --- | --- | --- |
| `specs/die_hard.spock` | `die_hard` | 0 | `eligible` | `9b151d7fd6fe7e1d38d07c4355751424d5d7f92896f8492623d3f4c5fc9f5439` | `aca1574fa1d0f6486b40b054b5e6c50f247f33cae5cc521ba0de0ddff154c0e3` |
| `specs/two_phase_handshake.spock` | `mc` | 2 | `unsupported` | `3b2d9bc6d939cdc681ffbd905132b392a149a2e014df7666fdec0d54330a6d37` | `a82b4363c8e4f8a53d92c358fa26b81786b95ee425659c2013b661650455d5d4` |
| `examples/fp_drift_vs_rational.spock` | `f16_overflow_nan` | 0 | `eligible` | `7dcc318dafee82846c01f1a708cc60b7815752cc8a5e9aed7b9d6453c6ed7803` | `909b8e232f45885d649164885a40de74e9893c2c105ef4d21aa7d4a7794714a6` |
| `examples/fp_drift_vs_rational.spock` | `f32_accumulation_drift` | 0 | `eligible` | `7dcc318dafee82846c01f1a708cc60b7815752cc8a5e9aed7b9d6453c6ed7803` | `4f8ab018911fc8daee56b137bdcb0b72e64fc130c3d93611fac072469aadc17b` |
| `examples/token_bucket_rational.spock` | `uncapped_burst` | 6 | `unsupported` | `b18b36b253541bbf6f271d1a40fc80a9a9bf78a8bed1a781f2ac0f4a6b87b24d` | `02633543ddac8a47bda87ec07f09fb5353284e8d7b8b93daa851ffcde41dc00e` |
| `examples/fee_split_rational.spock` | `rounding_dust` | 2 | `unsupported` | `819c915a85e2485365ff5684367ed42a7c4a698d74b7a08241ee90289f1ff311` | `f8c029cf791cff6e7ea204db57c91b80f42c2000d23759e5584c433e689ebcde` |
| `examples/quorum_rational.spock` | `half_quorum_splits` | 0 | `eligible` | `8c5f013aa8d772550e0cdbe813b1aad1b4650266a092075ab33d0acee0b59a17` | `c3783481eed2bbdd926dfb5eaca302b5069d6999b1d468fbfbb7477e3f0adbfe` |
| `examples/quorum_rational.spock` | `supermajority_intersects` | 0 | `eligible` | `8c5f013aa8d772550e0cdbe813b1aad1b4650266a092075ab33d0acee0b59a17` | `777a5918bde0fb06d04586964d26fde1177420e6ad8a5f14aad6e6111f2497bc` |
| `examples/wait_for_deadlock.spock` | `unordered_locks` | 6 | `unsupported` | `9ce5ff1c66216e7ecf60839c1651e1a145838f6c194a3548b202435ce0185e36` | `7cc9a288823746a0a7ebbc2b8c04ce9315552e3cc77a8e3edefd3409dd459bfc` |
| `specs/least_circular_substring.spock` | `medium` | 13 | `unsupported` | `59d999ca177f32641b93cbce9750cda86b3e50340614964fcc03ca7eae9e0818` | `aebd72c4b130e82c6608ae906463b7bd4ccc9ed3b80e2c6502a4ae4e3e15ce10` |
| `specs/least_circular_substring.spock` | `small` | 13 | `unsupported` | `59d999ca177f32641b93cbce9750cda86b3e50340614964fcc03ca7eae9e0818` | `e4ca601124015f9b97869a13cdb8856f350cd88817b6338cb83615a6aee647fa` |
| `specs/hanoi.spock` | `five_disks` | 1 | `unsupported` | `03e6cbf27fc843d6fcc53eac8a4605316f274a1d675e5ee7496fff7aa6981cca` | `986aa3a523ed21950e2d33346434f508877698f8444b9c826170f22315b80bd8` |
| `specs/hanoi.spock` | `three_disks` | 1 | `unsupported` | `03e6cbf27fc843d6fcc53eac8a4605316f274a1d675e5ee7496fff7aa6981cca` | `c0b5080cf69e37746062ecc9eab9ba3201f3c911def0e5e67dfc0405a01eebd1` |
| `specs/key_value_store.spock` | `small` | 9 | `unsupported` | `eccdd13e760391cbea455bebb4572171041e77371ff56d4659beda79187f8edd` | `55e358ddc4f9d9f9b61fb466abda80f23b5405b91d355c6066750bd8646e3c66` |
| `specs/missionaries_and_cannibals.spock` | `three_each` | 1 | `unsupported` | `630b210638d24b4fa724c6d219fd3104c25c2e59ba065250af98628134d5757e` | `66c8b835e9bd576a615c0b8dbd1d2eea768d282c675e55465e991807748a20c4` |
| `specs/spanning.spock` | `mc` | 3 | `unsupported` | `f7fde5a985c798677fade5f42ab11c96f8293a479be79b671b378f3772bca0df` | `6bfedcf4045cb9a3a85f817b8e682ed057c230393f960e3f0f27387b1cb73357` |

Two additional controls from the seven CLI rows reproduced opposite
order decisions under the same diagnostic settings. Both stopped at
the state budget. They are excluded from the 16 above.

| Entry | Selected model | Step::Bind count | #608 | Source SHA-256 | IR SHA-256 |
| --- | --- | ---: | --- | --- | --- |
| `specs/packet_sequence.spock` | `wrapped` | 0 | `eligible` | `b6f556459140197d43b4eaa315c7c833eede5dd924c73ef5df255d2bb3fb54da` | `c15c169cc8742acab8b6f599522812627eb820c90e7985070b0d98540c5c1815` |
| `specs/lost_update.spock` | `one_proc` | 2 | `unsupported` | `5e7fd5521f8c0f78b8e81eb684e00dee9a2882d161b7645b96b7ad50753b470e` | `555c8d904d0a5c12dda003c1f1f2bcc7eae1913fc1830c65f2e1ade54f33433f` |

## Evidence and limits

* [Census 50726205396](frozen/50726205396/inventory.json) used
  [producer c0281b60f](https://github.com/vrai-lang/vrai/tree/c0281b60f2d649c10cdde29a34c16084d08becf1/ci/experimental/b0-compare).
  Select current rows with `b1-language-surface` true in the order of
  the [blocker table](b1-candidates.md). Entry names are relative to
  [the frozen spock tree](https://github.com/vrai-lang/vrai/tree/f43eaed74f3820f9f85fc8a578dba2cc03ef6a4c/spock).
  This manual analysis leaves all catalog decisions intact. Blocker
  completeness is relative to that catalog.
* [Route run 50723645764](https://github.com/vrai-lang/vrai/actions/runs/50723645764)
  at `0bebbf062a73bbb0fceee9a44dfe36e767b98a1d` used CLI revision
  `cd26ecc945029b9f5f5d86f511768581bd6c6051`. Its `route_check.py` and
  `route_report.py` match the census producer byte for byte.
  The artifact `route-crosscheck-50723645764` contains
  `route-crosscheck.json` with SHA-256
  `0071630998c32566ff8a53c8326116161410284457bfd5a3717e9fac2cb35956`.
  The [route harness](https://github.com/vrai-lang/vrai/blob/0bebbf062a73bbb0fceee9a44dfe36e767b98a1d/ci/experimental/b0-compare/route_check.py#L48-L88)
  requires fresh extraction and hashes the graph files on disk.
  All 558 rows match the census on snapshot, entry, model, revision,
  observed source digest and static eligibility. The run supersedes
  [50717534013](https://github.com/vrai-lang/vrai/actions/runs/50717534013),
  which copied expected digests and misidentified the three decoder stops.
  The routes, CLI exits, verdicts, reasons and details agree across runs.
  All 27 candidate routes say `recording`. The 16 capture exclusions,
  four load failures and two decoder failures all exit 150. For the
  16 capture exclusions only the separate IR diagnostic measures #608.
* [Strict run 50699699271](https://github.com/vrai-lang/vrai/actions/runs/50699699271)
  supplies the earlier comparison and ordinary Rust targets. Its
  `reports/current.json` has SHA-256
  `a0035ce10fb1cd38fe1c0d3ab470f084a30cf8b26e9abb6eb8704ca0c9603649`.
  Match each entry and model at the same revision and source digest.
  Rust reported 11 safe, 12 violations and four missing verdicts.
  Strict reported 16 unsupported, five evidence failures, four load
  failures and the two certificates above. The two hosted runs used
  different installations. Their results are separate observations.
