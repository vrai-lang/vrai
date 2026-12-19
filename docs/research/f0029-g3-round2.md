# G3 round 2 and combined coverage priorities

**Round 2 did not pass.** The coordinator commissioned a new independent
author under the [same published freeze](https://github.com/vrai-lang/vrai/issues/556#issuecomment-7873329943).
The protocol was `d89fabaa8`, the installed driver `6b56457b9`. The
coordinator sealed results before disclosure. All 21 selections loaded,
all stopped as unsupported and none reached a verifier. No goal was
refuted, no resource cap was hit and no certificate was issued. Zero
model-specific Lean or frontend changes. Keep this score and the
[round 1 score](f0029-g3-round1.md) intact. Both rounds now supply
regressions. Round 3 requires a new freeze and a new independent author.

| Track | Matches | CLI wall sum | Peak bytes | Capture SHA-256 |
|---|---:|---:|---:|---|
| Finite | 0/10 | 18.028 s | 506,822,656 | `b1b18f38b5b4efa7b994eb678f8efd60795274b964a9ba2688cd7933ce60cda4` |
| Fixed induction | 0/6 | 10.326 s | 955,924,480 | `13761507eac9bf4e8d49722c0b31c84d10d39ff8f0f885d9a51d8685f8e3db31` |
| Every positive size | 0/5 | 8.547 s | 956,530,688 | `0568d2a84fcfdaaa6a3116fec63d9cb3538cd7296c7bd12b55691afdd829c278` |

## Why the same message recurs

The [frozen single-file resolver](https://github.com/vrai-lang/vrai/blob/d89fabaa8525f7b84a2333240d4a4cd3debe78bb/formal/experimental/f0029/ModelBlocks.lean#L249-L254)
selects the simple atom grammar for all 21 requested graphs. Its single
`declarations` error covers state types, initializers, helpers and
dispatch. The finite driver exposed it nine times. c10 successfully
split the constraint list but then hid the base program failure behind
a constraints message. All eleven induction probes reported the failed
requested view before considering strengthening or family obligations.

After disclosure I checked the snapshots, answer commitments and
exported graph identities with the frozen readers. Guarded probes
on the unmodified graphs found valid atom headers in every case. The
other block reader accepted and typed the actions and declarations of
all 17 models without stored naturals in isolation. The four remaining
models first failed column formation. Neither the generic helper nor
the position of `inductive` caused a first refusal.

## Classification against the frozen instructions

Use the [same interpretation](f0029-g3-round1.md#classification) as
round 1. A means an advertised feature the driver refused, B outside
the explicit list and C ambiguous. Each row has the same classification
for file and first stop. **12 A, 4 B, 5 C**. The B cases use stored
`Nat`, distinct from expressly listed `Nat` specialization. The C cases
express guarded writes as conditionals with an unchanged-state return.
The family text left it unclear whether a false guard could yield a
stuttering successor. The conditionals themselves are listed for finite
models. Treat all 21 as coverage targets, regardless of wording.

All selected names are `subject`. Lines refer to the corresponding
sealed `spec.spock`. Expected outcomes are from the key, not driver
conclusions.

| ID | Class | Expected | First rejected construct and later dependencies |
|---|---|---|---|
| c01 | A | Safe | L21 conditional `dock` returns a complete state or `self`. Also `sail`. |
| c02 | A | Violation 1 | L22 `load` branches on the stage at a worker. Same shape in `store`. |
| c03 | A | Generated violation | L14 `flip` returns a complete `State` on a receiver. Then `pour` and `drain` have conditionals. The range is accepted. |
| c04 | B | Safe | L12 `stock: Nat`. Then conditional ship, specialized pick with natural arguments and widening into integer arithmetic. |
| c05 | B | Violation 1 | L13 `strikes: Nat`. Then conditional hit, integer pick and mixed addition. |
| c06 | A | Safe | L11–12 nested initial `any` over two nodes. Also conditional `pass`. Keep all distinct starts. |
| c07 | A | Violation 2 | L11 initial `any` with three arms including a duplicate. Then conditional updates. |
| c08 | B | Step fault | L4 `till: Nat`. Preserve negative subtraction on an enabled return as a fault. |
| c09 | B | Predicate fault 2 | L12 `fuel: Nat`. Check the fallible first actual to `pick` even when its body selects the second. Preserve the generated slot. |
| c10 | A | Safe with constraints | L14 `toggle` has two different record results. Check the filtered boundary. |
| d01 | A | Safe | L16 `lane_a` conditional. The symbolic predicate also needs field addition in `tally`. |
| d02 | A | Open safety | L15 `pour` conditional. Also field addition in `conserved` and checked decrements. |
| d03 | A | Safe | L15 `stride` conditional. Also repeated field addition in `double`. |
| d04 | A | Open preservation | L15 `advance` conditional. Also check the increment of `laps`. |
| d05 | A | Safe | L16 `climb` conditional. Also field subtraction in `gap_exact` and checked decrements. |
| d06 | A | Open preservation | L15 `inc_a` conditional. Also ordering a fallible sum in `pair_cap`. |
| e01 | C | Safe | L14 `arm` conditional on `Idle`. The pair test combines equality, disjunction and membership. |
| e02 | C | Safe | L14 `raise` conditional with an `else if` at L16. Preserve both enabled writes and the unchanged case. |
| e03 | C | Safe | L14 `energize` conditional. The pair test uses complementary membership tests. |
| e04 | C | Open preservation | L14 `wear` conditional. The predicted failing write is `restore` beside a rusty or broken tile. |
| e05 | C | Open preservation | L14 `swing_open` conditional. The predicted breaking write opens a door beside a jammed one. |

### Strengthening checks before another key

Three predictions warrant review. The driver conjoins the requested
invariants and the additional predicates. For d02 the author's proposed
`tank = 7, reserve = -1` already falsifies the requested `within`.
It cannot witness a failure under that conjunction. For d04, take
`pos = 4` and `laps = 2^63 − 1`. The precondition holds and `advance`
overflows the lap counter. For d05 put `M = 2^63 − 1`, `hi = 4`,
`lo = 4 − M` and `gap = M`. The ordering, ceiling and exact gap hold
but the enabled lift overflows the gap. Step safety precedes preservation.
These are observations about obligations. Reachability is unknown.
No answer or score changes.

## Combined ranking

Of 40 unsupported selections across both rounds, 14 stopped first on
action conditionals, eight on full record returns, seven on stored
naturals, five on missing atom declarations, three on initial choices,
two on actor binders with arms and one on a sequence literal. Each
selection occurs once. Later obstacles overlap.

1. **Actions and choices first (27).** Bring conditionals and explicit
   initial choices forward alongside complete records and multi-arm
   dispatch. Preserve the difference between a disabled guard and an
   enabled stutter. This addresses all first stops in round 2 except
   four natural columns.
2. **Stored naturals (7).** Move ahead of atom-free headers. Retain
   signed bounds, narrowing faults, generic arguments and map writes.
3. **Fixed headers without atoms (5).** Retain the independent integer
   and Boolean state cases, including integer tables.
4. **Family proof prerequisites (11 overlapping).** Every family in both
   rounds fails the existing sufficient freshness condition. Keep the
   all-size proof. Handle guard and stutter branches and prove the actual
   pair predicate, including equal indices.
5. **Sequence literals (1)** if cheap. Separately measure what checked
   arithmetic still blocks in induction. Future extensions require their
   own driver evidence.

These numbers are opportunities to pass a frontend check. Only a checked
receipt or a correctly diagnosed open obligation earns the corresponding
result. Leave G4 on hold.

## Component checks after disclosure

With the first action and choice changes, guarded stock kernel checks
on the original exported graphs closed round 1 c03 (24 states) and
round 2 c01, c06 and constrained c10 (26, 12 and 11). Replays checked
round 1 c04 and c10 and round 2 c02, c03 and c07, including c03's
generated predicate. Round 1 fixed wiring also passed all induction
phases. Round 2 d04 stopped at step safety. The first round's pool
family still failed the label exclusion proof. These are component
checks pending installed reruns. The sealed scores above remain fixed.

The stored-natural extension adds a typed narrowing step, an independent
source result and two proof branches in `ValueIn.typed` and
`ValueIn.preserves`. Existing completeness automation covered the new
constructor. Shared scalar actuals still use the raw checker. A nested
arithmetic actual is checked before calling the generic function, even
if the function ignores it. Signed comparisons widen reads.

The same component checks closed round 1 c05 (81 states), constrained
c07 (36) and round 2 c04 (71). They replayed step faults on both c08s,
the second invariant in round 2 c05 and a predicate fault in slot 2
in c09. Ordinary Rust checking agreed on all seven, including the three
closure counts. The largest sampled verifier peak was 1,621,458,944
bytes on c05 in round 1. Three new driver controls check two-state
closure, negative map storage and eager evaluation of an ignored actual.
They were all refused before the change.

Routing atom-free fixed models to the existing declaration environment
let round 1 pipeline pass all induction phases with its integer keys.
Multi-element literals use ordered singleton concatenation. The reader
model replayed a predicate fault in slot 2 after three states, as in
ordinary execution. Both changes reused the existing proofs unchanged.
New controls cover an atom-free integer table and all three positions
in a sequence. Of twelve disclosed fixed inductions, two now prove,
d04 leaves step safety open and nine still stop on arithmetic expressions
in the symbolic reader. These refusals carry no violation claim.

### Family proofs

The probe and kernel now check the same declaration list for an exact
stem plus a canonical positive decimal suffix. Two new general lemmas
and one edited proof (`fresh`) retain exclusion for **all** sizes.
The driver regression pairs a short binder with a two-label anchor,
then introduces an actual declaration collision at label three.
The first proves for every positive size. The second is unsupported.

Reflect each guard in order and retain its hypothesis on the path to
the write. A stutter reuses the current table and assertion. For
Boolean pair predicates, instantiate the hypothesis on the two
arbitrary endpoints and the actor, including both orders and diagonals.
The existing forbidden-pair tactic still handles universal guards.
The fallback uses Lean's built-in simplification and `grind`. The
kernel still checks the symbolic successor equation, every generated
proof and the anchor. No SMT, size enumeration or input-specific Lean.

| Disclosed track | Every positive size | Open preservation, first write |
|---|---|---|
| Round 1 | c04, c05, c06 | c01 Open, c02 Busy, c03 Hot |
| Round 2 | e01, e02, e03 | e04 Fresh, e05 Open |

The generator proposed 31 write obligations across the eleven graphs.
The six successes checked all 18 of their writes. The five controls
left actual postconditions open in `ParametricStep`. A failed proof
does not establish reachability or a violation. The original transaction
commit family still proves and removing its abort guard still leaves
preservation open. The step phase on disclosed inputs took 0.65–0.77 s
with at most 999,260,160 bytes peak RSS per guarded process.

### Acceptance boundary

The final component run of the finite templates checked all 18 selectable
graphs, seven closures and eleven replays, including both constrained
closures. The two absent model names from round 1 remain unmodified.
The largest finite verifier peak in that pass was 1,622,147,072 bytes.
All checks used the pinned toolchain through `lane_lean.py`, one thread,
16 GiB. The source, evidence, lowering, resolution, meaning and frame
controls passed. Keep the experimental gate pending the installed
`experimental-driver-test`, both `experimental-g2-run` comparisons,
independent review and coordinator scoring. No blind credit follows
from these component checks.
