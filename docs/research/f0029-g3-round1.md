# G3 round 1 decision record

**G3 did not pass.** The only certified outcome was finite
c02, a generated-bound violation with a four-state replay. It matched
the key. No certified result contradicted an answer. None of the twelve
generalization cases reached a proof obligation. Keep all 22 originals
in their tracks. No substitutions, changed answers or retrospective credit.

[Freeze](https://github.com/vrai-lang/vrai/issues/556#issuecomment-7873329943)
and [input and capture seals](https://github.com/vrai-lang/vrai/issues/556#issuecomment-7873614267)
bind driver `6b56457b9` and protocol `d89fabaa8`. The coordinator recorded
publication before commissioning the independent author and sealing before
answer disclosure. The first checkout mismatch stopped before any invocation.
The sealed run used a clean protocol checkout. The host ran
`experimental-g3-capture`, `experimental-g3-score` and `experimental-g3-review`.
All three scores exited nonzero on mismatches.

| Track | Matched | Unsupported | Evidence failure | CLI wall sum | Peak RSS, bytes | Artifact bytes |
|---|---:|---:|---:|---:|---:|---:|
| Finite | 1/10 | 7 | 2 | 12.053 s | 644,153,344 | 8,841 |
| Fixed induction | 0/6 | 6 | 0 | 11.789 s | 956,579,840 | 0 |
| Every positive size | 0/6 | 6 | 0 | 9.546 s | 956,645,376 | 0 |

No submission required model-specific Lean or a driver edit for the run.
One earned a kernel receipt (verifier peak 644,153,344 bytes).
No verifier ran on the other 21. The receipt relies on the Surface
export and quotation, CLI binding,
installed templates and verifier, and stock Lean 4.37.0 with `propext`,
`Classical.choice` and `Quot.sound`. No SMT, Rust search conclusion,
production-equivalence theorem or liveness claim. The limits were one thread,
a 16 GiB guard and 1,024 finite states. No resource cap caused these refusals.

## Classification

The [author instructions at the freeze](https://github.com/vrai-lang/vrai/blob/d89fabaa8525f7b84a2333240d4a4cd3debe78bb/docs/research/f0029-g3.md#L11-L79)
are the contract. **A** means a driver gap inside the published
subset, **B** an author deviation outside it, **C** ambiguous wording.
**File** assesses the submitted model. **Stop** assesses the first
rejected construct independently. An out-of-subset
file can expose a driver gap. These labels are an interpretation of
the prose, separate from the sealed outcomes.

Of **19 unsupported** cases, **12** stopped on an advertised feature,
**3** on an unlisted feature and **4** on ambiguous wording. Looking
at entire files instead gives **7 A, 7 B, 5 C**. The two wrong selections
and the one matched answer are outside both counts.

* For finite files I use the stated operations as a positive list.
  `require` implements a listed guard. An actor choice with several arms,
  a complete state update, a finite initial choice and a two-element
  sequence fit the stated features. No spelling restriction requires
  nested choices, a spread base or singleton literals.
* The finite list omits quantification, length, set algebra and set
  comprehensions. I count `all` and `exists` separately from Boolean
  connectives. This conservative reading also excludes the successful
  c02, which uses `all`. If finite quantifiers were intended, c10 would
  move inside. c01, c03 and c04 also use other unlisted operations.
  `Nat` is expressly allowed as a generic instantiation. Stored `Nat`
  columns fall outside the stated signed-integer and range data.
* Fixed induction allows ordinary user predicates and guards but leaves
  quantified guards unclear. It permits fixed integer tables. For a
  scalar-only model, “use fixed carriers” leaves unclear whether any
  carrier must exist. The family track explicitly admits two universal
  binders, equality, fixed-set membership and Boolean combinations.

### Finite

Five `Stop.declarations` results (c01, c03, c05, c08, c10), one
`Stop.action "start"` and one constraints diagnostic make seven refusals.
Line numbers refer to the corresponding sealed `main.spock`.

| Case and selection | Expected | File | Stop | First stop and remaining dependencies |
|---|---|---|---|---|
| c01 `reader` | Predicate fault, slot 2 | B | A | L10 `[5, 6]` in the tape initializer. The sequence reader admits empty and singleton integer literals. Both predicates resolve, including `.len()` and the nested index. Preserve the fault when the cursor reaches 2. |
| c02 `conveyor` | Generated violation | B | — | Matched. Bound on the map value fails before the user invariant. No user slot was refuted. |
| c03 `ring` | Safe | B | A | L26 `any p: Node` with two arms, one a nested choice. Both helpers and the `exists`/two-binder `all` predicate resolve. The block reader types this dispatch in isolation. The file also uses set union. |
| c04 `scheduler` | Invariant occurrence 1, slot 2 | B | A | L23 complete `Self { running: after, launches: … }` in `start`. Both guards, the local binding, field assignments and both predicates resolve. The block reader expects the owner name for a literal without a base. Set union, difference and `.len()` are also present. |
| c05 `dimmer` | Safe | B | B | L14 `level: Map<Lamp, Nat>` fails column formation before `Pick::<Nat>::either`. Also needs a full `State` result on a receiver, numeric actuals and conversion into `lag`. |
| c06 `table` | Deadlock | B | — | Exit 150 before checking. The only model is `pager` (L40). The set comprehension and intersection `&` occur here. Neither caused a measured refusal. |
| c07 `feeder` | Safe under constraints | B | B | L4 `sent: Map<Prod, Nat>`, also L5 `acked`. The final constraint list splits successfully. Reading its base fails before constraint resolution. Later syntax includes `any s in {0, 1}`, an action-level conditional returning `self` and a bound choice with arms. |
| c08 `depot` | Step fault | B | B | L4 `stock: Map<Bin, Nat>`. Later dependencies include a conditional return, complete `Self` and bound arms. Preserve the fault on decrement below zero. Erasing `Nat` to `Int` would change the test. |
| c09 `race` | Invariant occurrence 1, slot 2 | B | — | Exit 150 before checking. The only model is `box_office` (L42). No verdict on the proposed race. |
| c10 `ledger` | Invariant occurrence 1, slot 1 | B | A | L20 `any x in {1, 2}` in `init`. The simple initializer accepts typed domains and inclusive literal ranges. The helper also has a bare action `if` with `else { self }`. The block reader types both actions in isolation with `Pick::<Int>`. Preserve the first of two identical requests. |

### Fixed induction

All six reported `requested model frame, declarations or typing` on
the requested view, before checking the strengthened view. “Advance”
below means the author's prediction of an open `InductionAdvance`.

| Case and selection | Expected | File | Stop | First stop and remaining dependencies |
|---|---|---|---|---|
| c01 `wiring` | Safe | C | A | L44 nested `any r: Room` with two call arms inside a branch choice. The quantified `require all` and implications resolve. The existing block reader produces a typed dispatch and the symbolic step generator sees eight returns in isolation. |
| c02 `thermostat` | Advance | C | C | L35 begins with `init`. No atom binding. The block reader types the actions. Symbolic `cool` lacks field minus literal (`temp - 1`). A temperature of 5 with ceiling 6 admits a bad heating step. |
| c03 `courier` | Advance | C | C | L32 begins with `init`. No atom binding. Both complete `Self` returns also stop. The comparison `sent <= acked + 1` needs checked arithmetic inside an ordered test. |
| c04 `freight` | Safe | C | C | L50 begins with `init`. No atom binding. Four complete `Self` returns. The symbolic reader also lacks the weighted sum `2 * twos + 3 * threes`, fallible sums in guards and field minus literal. |
| c05 `pipeline` | Safe | A | A | L38 begins with `init`. No atom binding despite the explicit fixed `Map<0..=1, Int>` carrier. Both full `Self` returns also fail. The existing column and update readers handle the two integer keys in isolation. |
| c06 `buffer` | Advance | C | C | L36 begins with `init`. No atom binding. Both complete `Self` returns, `put - got` in the predicate and `held - 1` in the update also need support. The predicted first open phase needs review. |

**c06 has an earlier safety obligation.** Put `put = got = 2^63 − 1`
and `held = 1`. Both predicates and the dequeue guard evaluate true.
The original `got + 1` faults. I checked these subexpressions directly
with the installed interpreter. The [phase order](../../formal/experimental/f0029/driver.py#L254-L262)
checks [step safety](../../formal/experimental/f0029/InductionSafety.lean#L17-L20)
before preservation. A sound extension must account for this row even
though it need never be reachable. This does not refute
the reachable property. Keep the committed answer and the unsupported score.

### Every positive size

All six files are **A**. The same requested-view diagnostic hides a
complete `Self` literal with no spread base in the first helper. Every
`next` also combines an actor binder and multiple arms. All 19 helper
guards and field assignments resolve separately. The six quantified
predicates pass the family expression reader.

| Case and selection | Expected | File | Stop | First refused helper and property |
|---|---|---|---|---|
| c01 `canal` | Open `ParametricStep` | A | A | L20 `lift`, write `Open`. A closed cell beside a ghost can create a forbidden pair. |
| c02 `office` | Open `ParametricStep` | A | A | L20 `take`, write `Busy`. Free beside void can become busy beside void. |
| c03 `plant` | Open `ParametricStep` | A | A | L20 `fill`, write `Half`. The predicted failing step is the later `boil` beside void. |
| c04 `pool` | Safe | A | A | L20 `launch`, write `Run`. The diagonal instance of the pair property excludes `Err`. |
| c05 `furnaces` | Safe | A | A | L20 `warm`, write `Warm`. Dead cells must be all or none. |
| c06 `registry` | Safe | A | A | L21 `open`, write `Active`. A pair cannot mix healthy and failed phases. |

Two further obstacles make a syntax-only forecast unreliable.

1. [Label freshness](../../formal/experimental/f0029/ParametricInput.lean#L50-L73)
   drops the stem length from *every* declaration and checks whether the
   suffix consists of digits. The empty suffix passes that digit test.
   The sufficient condition fails on all six graphs, including parameter `w`
   for stem `wk`. Check the actual prefix and a nonempty positive numeric
   suffix, while retaining the no-collision theorem for every size.
2. [The step tactic](../../formal/experimental/f0029/ParametricStep.lean#L8-L24)
   introduces a forbidden conjunction and tries a universal guard.
   The [generator](../../formal/experimental/f0029/ParametricGenerator.lean#L41-L62)
   preserves disjunctions. c02 and c04–06 have an outer disjunction,
   and all six use local equality guards. Cover the updated index,
   untouched indices and equal indices with the actual predicate.
   An unsupported tactic shape cannot count as an expected open goal.

## Ranked work for a decision

**Start with complete record returns and bound choices together.** They
account for nine distinct first refusals across all three tracks. The
six family cases need both changes. Follow through to family proofs
before counting any benefit there. Compare each change on the installed
driver against these regressions and both unchanged G2 snapshots.

| Rank | Change | Distinct first refusals addressed | What still needs checking |
|---|---|---:|---|
| 1 | Accept complete receiver records in both action readers | 7 | Finite c04 and every family. Resolve `Self` against the owning declaration. Check every field exactly once, including missing and duplicate fields. Four fixed cases and finite c05/c08 also use this form behind other stops. |
| 1, paired | Allow actor binders with multiple arms | 2 more | Finite c03 and fixed c01. Preserve binder scope, branch order and fault behavior. Also needed in all six families and finite c07/c08. For the families, prove freshness and handle the pair predicates above. Expect three proofs and three genuine open obligations according to the key. |
| 2 | Read fixed models without a leading atom declaration | 5 | Fixed c02–06. Start with the integer table in c05. Four others need checked symbolic arithmetic. Cover overflow, evaluation order and false guards. Resolve the c06 phase discrepancy before another blind key. |
| 3 | Represent stored naturals, including map elements | 3 | Finite c05/c07/c08. Decide whether to widen the published subset. Check negative writes, arithmetic, conversions, constraints and choice syntax together. |
| 4 | Accept multi-element sequence literals | 1 | Finite c01. Check order, element typing and an out-of-bounds predicate fault. |
| 4, tied | Support explicit finite initial sets and action conditionals | 1 | Finite c10. Exercise generic calls, both starts, the unchanged-state branch and duplicate request positions. Also used behind other stops. |

The counts partition the 19 first refusals. They measure which cases
can advance to the next check. The number of new verdicts is unknown.
The [G2 backlog](f0029-g2.md#installed-measurement-before-automatic-retry)
still has seven explicit non-atom carrier refusals and six sequence
columns. Six and five respectively reached automatic retry. A model
with no atom declaration fails before [symbolic carrier sizing](../../formal/experimental/f0029/InductionColumns.lean#L106-L109).
A finite sequence literal and induction over a sequence column are
different tasks. Do not add those G2 counts to the estimates above.

Before another freeze, give authors an ordinary selection check for
the exact entry and model in the manifest. Spell out finite operations,
scalar-only layouts, quantified guards and checked arithmetic in the
author grammar. Report the failing declaration and construct with its
source span. Keep the sealed failures as regressions. Require fresh
independent inputs and both actual corruption rejections for graduation.

## Evidence behind the diagnosis

I compared the coordinator commitments, retained snapshots, answer
commitments and the author instructions at the frozen revision. For the
20 valid selections I inspected the exported graphs with the installed
readers under `lane_lean.py`. I evaluated individual subexpressions and
alternate reader paths in isolation to distinguish the first failure
from later dependencies. These observations supply no proof credit.
I did not rerun a different selection for either author error.

* [Finite proposal](../../formal/experimental/f0029/DriverSearch.lean#L64-L76)
  combines all failures on the [filtered path](../../formal/experimental/f0029/ModelConstraints.lean#L18-L25).
  [Induction applicability](../../formal/experimental/f0029/DriverProbe.lean#L9-L20)
  checks the requested program first. [Single-file selection](../../formal/experimental/f0029/ModelBlocks.lean#L249-L254)
  routes models without constants or assumptions back through the
  [atom-first header](../../formal/experimental/f0029/Frame.lean#L120-L132).
* [State columns](../../formal/experimental/f0029/ModelResolve.lean#L107-L134)
  omit `Nat`. [Sequence reading](../../formal/experimental/f0029/ModelResolve.lean#L456-L471)
  uses a [restricted expression grammar](../../formal/experimental/f0029/ModelResolve.lean#L254-L258).
  The [simple record and initializer](../../formal/experimental/f0029/ModelResolve.lean#L701-L740)
  and [helper and dispatch rules](../../formal/experimental/f0029/ModelResolve.lean#L803-L878)
  differ from the [block record](../../formal/experimental/f0029/ModelBlocks.lean#L6-L19)
  and [block traversal](../../formal/experimental/f0029/ModelBlocks.lean#L142-L178).
  The simple dispatch accepts binders with a block or arms without binders.
* [Symbolic ordering](../../formal/experimental/f0029/InductionColumns.lean#L206-L211)
  cannot consume the checked sums. [Symbolic subtraction](../../formal/experimental/f0029/InductionColumns.lean#L252-L261)
  handles a literal on the left.

### Review handling

The host rechecked c02, then failed looking up `safe` and `violation`.
A generated-bound replay is ineligible for both controls. At
`024236605`, the [reviewer](../../formal/experimental/f0029/blind_review.py)
reports both kinds in `unavailable` and credits neither. An eligible
corruption that fails its check still fails review. The original review
and freeze remain unchanged.

The missing-key regression reproduced both errors before the fix.
`experimental-g3-test` passed nine tests under optimized Python and
`experimental-g3-rehearse` passed on historical packets. The sandbox
blocked the nested guard launch. In a separate check I ran the installed
`FiniteVerify` directly through the lane guard on the same c02 packet
(0.613 s, 646,316,032 bytes). Its conclusion agreed with the host
receipt. Using the exact host verifier output at the transport boundary
with the patched reviewer retained all 22 check records, one matching
receipt and zero rejected corruptions. This is a regression check only.
The published freeze binds the original reviewer. No new end-to-end
host review or revised score is claimed.
