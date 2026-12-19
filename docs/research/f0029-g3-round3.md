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
