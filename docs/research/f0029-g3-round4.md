# G3 round 4 diagnosis

The [freeze](https://github.com/vrai-lang/vrai/issues/556#issuecomment-7875601505)
bound driver `9dcb1f1f3` and protocol `e75c967d2`. The coordinator
[sealed the captures](https://github.com/vrai-lang/vrai/issues/556#issuecomment-7875753955)
before opening the answers. The [blind score](https://github.com/vrai-lang/vrai/issues/556#issuecomment-7875759235)
is **15/20**. No certified verdict contradicted an answer.

| Track | Matched | Observed | Sum of CLI wall seconds | Peak bytes |
| --- | ---: | --- | ---: | ---: |
| Finite | 7/10 | Two safe, five violations, three unsupported | 59.647 | 864,370,688 |
| Fixed induction | 4/6 | One proof, three predicted open obligations, one phase mismatch, one unsupported | 72.879 | 1,095,696,384 |
| Every positive size | 4/4 | Two proofs, two predicted open steps | 81.248 | 1,138,409,472 |

## Five misses

A denotes a driver gap in the stated subset, B an author deviation
and C an ambiguity in the frozen instructions. There were no B cases.

| Case | Class | First stopping point at the freeze | Direct check after disclosure |
| --- | --- | --- | --- |
| f-c9ve `shelf` | C | L6 `impl<T> Slot<T>` precedes L17 `impl State` without an atom. The inline reader demands a single implementation. | Three-state step-fault replay. At zero stock L24 converts −1 to `Nat` before entering the helper. |
| f-w3ns `gauge` | C | L6 `impl<T> Pick<T>` precedes L18 `impl State` without an atom. Resolution stops before the two specializations on L27–28. | Five-state closure, both requested invariants and deadlock freedom. |
| f-e1ud `span_gap` | C | L6 `impl<T> Probe<T>` precedes L17 `impl State` without an atom. Resolution stops before L41. | Two-state predicate-fault replay. The generated bound is slot 0. Converting −1 in `gap_defined` faults at slot 1 before the false `ordered` in slot 2. |
| i-v7ha `lanes` | A | L8 `for i: 0..=1` in the initializer uses an anonymous integer type binder. L17, L23, L29 and L33 also use this form. L18 then needs two checked updates. | Fixed induction proves `at_most_four` with `nonnegative` and the generated bound. Ordinary Rust visits 25 states separately. |
| i-d2fr `armed_level` | C, phase | No unsupported syntax. L9 initializes `armed` to false. L31 returns that flag in the strengthening selected on L39. The requested L27 predicate holds. | Still inconclusive at `initialization`. The probe now reports `start[0] slot 1 inductive[0] State::is_armed is false`. |

The finite instructions allow zero atom domains and also refer to a
“simple atom layout” for generics. They leave a zero-domain helper
unclear. All three refusals have the same cause. The range binder
is ordinary fixed integer-table syntax. The [shared reader and ordered
write changes](f0029-g3-round3.md#fixed-models-with-helpers-and-table-updates)
were already under test on round 3 inputs before round 4 disclosure.
They suffice for all four refusals without changing any author source.

The phase table lists both initialization and base. The probe checks
every concrete start against the strengthened list before the base
proof. The key predicts `InductionBase` for i-d2fr, so the original
phase mismatch remains. The [runbook](f0029-g3.md) now states the
boundary explicitly. The diagnostic distinguishes action faults,
empty starts and failed predicates, naming the row, physical slot,
list and occurrence where applicable. A false auxiliary predicate
does not refute the requested property.

## Evidence and limits

The regression reader checked all 20 archived selections against the
external seals. The five direct runs used their original source bytes.
Generation and verification took 1.10, 1.44 and 1.10 seconds for the
three finite cases in table order. The lanes proof took 5.91 seconds,
peaking at 1,151,533,056 bytes. The four final kernel results use only
`propext`, `Classical.choice` and `Quot.sound`. The armed probe took
0.55 seconds and issues no receipt. The distinct i-p6ug control reports
`initialization: initial action faulted`. Further controls locate a
failed second start and a failed second strengthening after a generated
slot. These timings exclude export, installed transport and rechecking.

Use `experimental-g3-regress` for installed reruns. Its phase matching
and answer keys are unchanged. All disclosed reruns earn zero blind credit.
