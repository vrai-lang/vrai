# G3 round 3 diagnosis

**Two shared reader gaps come before symbolic arithmetic.** Of 14
unsupported inputs, seven first fail on an owner-named spread and three
on consecutive guards. The other four first fail on two atom-free
generic layouts, one anonymous integer-range binder and one subtraction.
The same summary message can describe several of these failures.

## Frozen results

The [published freeze](https://github.com/vrai-lang/vrai/issues/556#issuecomment-7874639135)
used driver `1cdd28aab` and [protocol `3fd53df87`](https://github.com/vrai-lang/vrai/blob/3fd53df87082d24984d00687c89812fdbcd3a500/docs/research/f0029-g3.md).
The first attempt refused runner drift before execution. The coordinator
restored the frozen runner, matched the lock, [sealed the runs](https://github.com/vrai-lang/vrai/issues/556#issuecomment-7874889832)
and [scored them](https://github.com/vrai-lang/vrai/issues/556#issuecomment-7874899290).
No certified verdict contradicted the key. No model-specific Lean.

| Track | Matches | Outcomes | CLI wall sum | Peak bytes |
|---|---:|---|---:|---:|
| Finite | 2/10 | One safe, one replayed deadlock, eight unsupported | 17.611 s | 697,679,872 |
| Fixed induction | 1/7 | One open safety obligation, six unsupported | 16.225 s | 1,059,733,504 |
| Every positive size | 6/7 | Three proofs, three predicted open steps, one initialization mismatch | 56.693 s | 1,123,467,264 |

After disclosure I checked all three capture seals, the freeze digest,
input and answer commitments, source bytes and both output hashes per
case. I exported the 15 misses into scratch space and ran guarded Lean
probes at `2d3f56be3` with the same resolver, model readers, fixed
column and action readers as the freeze. I tested isolated syntax
changes on copies only. The table gives the earliest blocking reader
and the next obstacle where observed. Passing a reader gives no verdict
credit. Preserve all three original denominators and results.

## First stops

A means a driver gap inside the published subset, B an explicit
exclusion, C ambiguous text. Of the 14 unsupported cases, **12 A,
zero B, two C**. The family mismatch concerns phase naming alone.
Lines refer to the sealed entry files. The key column records the
author's prediction.

| ID and model | Class | Key | First stop and isolation |
|---|---|---|---|
| cb2f117877b `steam_loop` | C | Safe | L3 `impl<T> Pick<T>` alongside L15 `impl Boiler`, with no atom. The inline reader requires one implementation. Also L39 `Boiler { ..self, … }`. |
| c38bddd0227 `countdown_gauge` | C | Step fault | L3 `impl<V> Choice<V>` alongside L15 `impl Gauge`, again without atoms. Also L22 and L26 `Gauge` spreads. The unused natural argument still needs eager checking. |
| c24eda541b0 `ticket_desk` | A | Safe | L22–23 second `require` in `draw`, repeated at L33–34 in `admit`. L35 and L40 also spread with `Desk`. |
| c49b9ad946b `twin_pumps` | A | Generated failure | L15 `Tank` spread in `stroke`, also L19 in `swap`. The bounded table resolves. |
| cb415877513 `burner_pair` | A | Invariant 1 | L15–16 second `require` in `look`, then L17 `Kitchen` spread. |
| c94cdc09200 `ring_scanner` | A | Predicate fault, slot 2 | L14 `Scanner` spread in `advance`. The same indexed read resolves when only the record name changes. |
| c61875e7156 `saved_panel` | A | Invariant 1 | L22 `Panel` spread in `silence`. The L17 `Self` spread in `trip` already works. All four starts load after the spelling change. |
| cf94af1c4d9 `small_yard` | A | Safe, constrained | The filter splits successfully. L22 `Yard` spread in the second branch of `load` fails in the base program, also L30 in `unload`. Locals and `CAP` resolve. |
| c24322750eb `tank_plant` | A | Open safety | L14–15 second `require` in `drain`. Combining the guards exposes L16 `self.level[t] - 1` in fixed action generation. |
| c387ec14fa3 `narrowing_window` | A | Safe | Both requested and strengthened views load, including both guards. Claims pass. L21 `self.hi - 1` in `lower_ceiling` has the read on the unsupported side of subtraction. |
| ceaeb27843e `parcel_dock` | A | Open preservation | L13 `Dock` spread in `stage`, also L17 in `ship`. Changing the spelling exposes both returns. |
| cab061071e0 `press_latch` | A | Open base | L13 `Latch` spread in `press`. After that, L8 starts disarmed and L22 requires armed in the strengthening. Expect an early initialization refusal. |
| c6397a6a7d5 `coin_purses` | A | Safe | L7 `for i: 0..=1` in `start` needs an anonymous range as a type binder. Replacing that binder alone by `in` reaches L16 `any`. L19–20 `all` have the same issue. With all four switched to `in`, claims pass and the action hits symbolic arithmetic. |
| c4099cde4fb `lane_mill` | A | Safe | L18 `Mill` spread in `load`, then L22–23 consecutive guards in `finish` and L24 another spread. Correcting both forms exposes four returns. |
| c6e8814b24b `lamp_family` | C, phase | Open base | No unsupported construct. L8 starts every key at `Dim`. At L28 take equal keys. The negated conjunction is false for any positive size. The anchor check reports `initialization` before the sealed key's `ParametricBase`. No step obligation runs. |

The runbook allows zero atom domains but asks for generics in the
“simple atom layout.” It does not say whether that layout needs a
positive number of domains. For both generic cases, adding a dummy
atom alone or swapping the spread spelling alone still failed.
Together those diagnostic edits admitted the requested views. The
integer-table subset specifies no restriction to `in` binders. The
phase table lists initialization and base without explaining which
reports a false anchor. Clarify both distinctions before another freeze.

## Work order

1. **Owner-named spreads and adjacent guards.** Eleven inputs use the
   former and four use the latter, with three in common. The
   [atom reader](https://github.com/vrai-lang/vrai/blob/1cdd28aabcab68bdeed9a6f886f9e503f8291615/formal/experimental/f0029/ModelResolve.lean#L729-L739)
   and [block reader](https://github.com/vrai-lang/vrai/blob/1cdd28aabcab68bdeed9a6f886f9e503f8291615/formal/experimental/f0029/ModelBlocks.lean#L6-L15)
   accept the actual owner for complete records but insist on literal
   `Self` for a spread. Require the exact enclosing owner or `Self`,
   a receiver, unique known fields and the correct base. The atom
   reader's `guarded` accepts one simple guard while the block reader
   already sequences guards. Preserve disabled steps and faults in
   source order. These two changes address ten first stops.
2. **Checked symbolic arithmetic.** Keep the nine earlier misses and
   add the three fixed cases above. Check every intermediate result
   under its evaluation guard, including lower bounds on naturals.
   A failed safety proof cannot establish a violation.
3. **Atom-free generic layout and anonymous range binders.** Preserve
   declaration identity, eager conversions and the declared domain.
   Distinguish missing coverage from a failed proof. Rerun disclosed
   inputs as regressions only, through the installed driver.

## Disclosed reader regressions

After the two shared changes I ran the driver leaves directly with
`lane_lean.py` and the 16 GiB guard on unchanged exports. These are
local kernel and diagnostic checks. The installed CLI suite and sampler
review are separate. No model-specific Lean, strategy changes, new
proof templates or edits to general proof bodies.

* The kernel checked the 82-state ticket desk and 25-state constrained
  yard. It replayed the generated failure in twin pumps (five states),
  burner invariant 1 (five), scanner predicate fault at slot 2 (three)
  and panel invariant 1 (one). The two atom-free generic files still
  stop at declarations. Peak verifier RSS among the six was 2,106,343,424
  bytes for the desk.
* Fixed induction proved the mill with both supplied strengthening
  predicates. The dock left `staged ≤ 5` open in preservation. The
  latch stopped at initialization. The plant and window stopped at
  arithmetic, the purses at the range binder. No failed obligation
  counted as a violation.
* Three new automatic-driver fixtures all stopped at resolution before
  the change. Both record readers now yield a two-state closure when a
  first guard disables an overflowing second one. Enabling it yields a
  two-state step-fault replay even with a false third guard. Ordinary
  Rust reached two states in both safe cases and reported integer
  overflow at the second guard of the control. Raw controls also reject
  a wrong owner, absent receiver, duplicate field and unknown field.

## Checked arithmetic in fixed induction

The fixed strategy consumes [checked integer expressions](../../formal/experimental/f0029/InductionNumeric.lean)
in guards, updates and predicates. The generator supplies a tree of
reads, sums, differences, products with a closed factor and conversions
to `Nat`. The kernel checks its evaluation against the independent
source equations. A separate validity condition requires each operation
to fit signed 64 bits and each narrowing to yield a nonnegative integer.
Natural scalar and table columns also carry the lower bound in the row
domain. The proof checks both success and truth of an evaluated guard.
An earlier false guard skips the rest. A fault cannot become a successful
false test under negation. Linear arithmetic uses Lean core `omega`.
There is no SMT, state search or per-model Lean.

The installed consumer is `experimental-driver-test` with automatic
selection from a supplied strengthening. A mixed natural balance and
signed counter exercise a conserved sum and a short-circuited guard.
Ordinary Rust explores four states. Three changes separately expose a
negative storage conversion, overflow in an intermediate sum whose
mathematical result would fit, and overflow on the right of a disjunction.
Each leaves `InductionSafety` open. Multiplying two state reads is
unsupported. None of these outcomes supplies a counterexample receipt.
The generator also refuses a fallible test as the selector of a
value-level conditional and a checked result in an unhandled value
position. This scope does not include general nonlinear arithmetic.

Twelve general lemmas cover integer evaluation, successful comparisons,
Boolean outcomes and guarded steps. Two shared proof tactics for the
domain and invariant received edits. The equations for individual inputs
are generated. No changes to the safety, preservation or verdict statements.
An early broad simplification removed a final conjunction needed by
the store's set proof. Keeping arithmetic simplification inside the
relevant proof branch restored the 39-return store proof.

The [quota fixture](../../formal/experimental/f0029/fixtures/quota.spock)
checks the same proof generator on a natural table, a quantified sum
bound in both the guard and invariant, and a decrement at a chosen
key. Before the change the probe rejected `Quota::bounded`. The new
templates proved safety in 5.37 s with peak RSS 1,094,811,648 bytes.
Ordinary Rust explored 16 states. No additional proof edits were needed.

### Arithmetic regression results

All nine earlier arithmetic refusals and the two exposed in round 3
reached obligations on their original exports. Five closed, three
stopped in safety and three in preservation. The table uses the
conjunction of the requested invariants and supplied strengthening.
The example rows illustrate failed induction obligations. Their
reachability is unknown. Let `M = 2^63 − 1`.

| Round and input | Kernel result or first open obligation | Wall s | Peak MiB |
|---|---|---:|---:|
| 1 c02 thermostat | Preservation, heat at temperature 5 with ceiling 6 | 4.13 | 1011.5 |
| 1 c03 courier | Preservation, acknowledge with zero sent and acknowledged, inflight true | 4.30 | 1030.8 |
| 1 c04 freight | Proved, including the weighted sum | 6.53 | 1140.9 |
| 1 c06 buffer | Safety, dequeue with `put = got = M` and `held = 1` overflows | 4.14 | 1053.3 |
| 2 d01 tally | Proved | 6.43 | 1103.2 |
| 2 d02 conserved | Proved | 5.62 | 1095.2 |
| 2 d03 double | Proved | 5.60 | 1048.9 |
| 2 d05 gap | Safety, lift with `hi = 4`, `lo = 4 − M` and `gap = M` overflows | 4.41 | 1078.2 |
| 2 d06 pair cap | Preservation, increment `a` at `a = 2, b = 4` | 4.66 | 1046.7 |
| 3 c24322750eb tank plant | Safety, drain at the minimum signed level with drained false | 3.84 | 1032.6 |
| 3 c387ec14fa3 narrowing window | Proved | 5.32 | 1054.8 |

Three key predictions differ. Round 1 c06 expected preservation and
round 2 d05 expected a proof. Step safety fails first in both. Round 2
d02 expected an open safety obligation. The suggested row with
`tank = 7, reserve = −1` violates the requested `tank ≤ 6`, which
the induction hypothesis includes. The original blind scores stand.

The 68 guarded Lean invocations took 54.99 s in aggregate with maximum
RSS 1,196,359,680 bytes under the 16 GiB limit. Times run from the
probe through the first open obligation or the final theorem. They
exclude export, installed CLI transport, receipt rechecking and
diagnostics. The five final axiom reports list only `propext`,
`Classical.choice` and `Quot.sound`. Use `experimental-g3-regress`
for installed reruns. These disclosed inputs receive no blind credit.

## Fixed models with helpers and table updates

At `9dcb1f1f3` the host driver, record and CTI suites passed. Both G2
snapshots retained all 42 per-case outcomes, including 20 automated
verdicts. The disclosed reruns matched 19/22, 18/21 and 19/24. Three
remaining frontend refusals came from round 3. The table below records
direct checks on the unchanged inputs after extending the readers.

| Selection | Stock kernel result | Wall s | Peak RSS MiB |
| --- | --- | ---: | ---: |
| `steam_loop` | Closure over 70 states in two chunks, both invariants and deadlock freedom | 2.77 | 1135.8 |
| `countdown_gauge` | Three-state replay of a step fault. An unused actual argument still converts −1 to `Nat` | 1.21 | 649.4 |
| `coin_purses` | Fixed induction proves `all_nonnegative` with the supplied `all_capped` and generated bounds | 6.36 | 1094.0 |

Times sum guarded Lean invocations from generation or probe through the
final theorem. Peak is the largest process RSS under the 16 GiB guard.
All three axiom reports list only `propext`, `Classical.choice` and
`Quot.sound`. Ordinary Rust exploration separately found 70 states,
the same three-state fault trace and 11 states respectively. The fixed
proof never enumerates reachable states. These checks omit installed
transport, receipt verification and scoring.

The atom-free reader now consumes the same optional generic helper
pair as the atom reader. It retains the original graph, implementation
position after leading types, owner and specialization. It still requires
one scalar family in the supported position. The new finite controls
specialize a helper at both `Nat` and `Int` following a variant declaration.
One closes over two states. Changing only a discarded argument yields
a one-state step-fault replay.

In `coin_purses`, anonymous type binders occur in construction, choice
and quantification. They admit closed signed literal endpoints. Five
reader controls cover inclusive and exclusive ranges, invalid endpoints
and an exclusive endpoint with no representable predecessor. The
reader conservatively refuses the last case. Resolving the binders
alone exposed a second refusal, `update on non-map`, when the second
write followed a fallible first write.

The fixed generator checks keys against the original table domain.
It preserves every pending update in the step equation, proves each
operation succeeds in order and only then forms the row for preservation.
Equal arithmetic expressions at different writes need distinct rewrites.
Three new induction controls use keys 2 and 3 with an exclusive choice
bound. A transfer and a repeated same-key write prove. A checked
addition that overflows before a constant overwrites it leaves
`InductionSafety` open. Rust witnesses overflow from the initial row.
The open proof alone supplies no violation receipt.

The five new `experimental-driver-test` cases use automatic selection.
The batch changes generated proof steps without editing an existing
theorem body or introducing model-specific Lean. Installed regression
scores and blind validation remain separate from these direct checks.
