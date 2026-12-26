# Ranks from the source alone

`propose.py` takes a source and the name of a model, and looks for the measure that `../check.py` needs. No hand-written
proposal, hint, table or option is an input. It is untrusted: a request is won only when the kernel checks the whole `Full` claim
of `ProgressStatementV11` and the audit passes. No ledger counts it.

## First run: 1 of 18, and 1 of the 7 that could be won

This is the run before any rule was added because of a failure
([hosted](https://github.com/vrai-lang/vrai/actions/runs/51761479111), `2dc539b4d`, policy `c1bfc140a99439ee`). `measured.tsv` has every
row of it. It stays the first number, and each later one has to stand next to it.

| Requests | Result | Invariant | Region, rank, helper | Why it stayed open |
|---|---|---|---|---|
| `consensus::live` | **won** | declared | guessed: everywhere, 0, the only clause | |
| `cat::odd_boxes`, `even_boxes` | open | declared (there are none) | missing | descent: no guess of 71 falls |
| `reachable::mc` | open | declared | missing | descent, see below |
| `binary_search::five_values` | open | missing | not looked for | safety: 120 CPU s used up |
| `span_tree::five_nodes`, `span_tree_test::four_nodes` | open | missing | not looked for | safety: the writer is stuck at the domain of a choice |
| `bcast_byz::no_bcast` | open | missing | not looked for | safety: 120 CPU s used up. No rank could win it |
| `quicksort::three_values`, `yo_yo_pruning` (2) | open | missing | not looked for | no skeleton for a set or a map of integers |
| `coffee_can` (3), `ddmin` (4) | open | not looked for | not looked for | no route for step properties |

"Missing" for an invariant means that no certificate was found from the declared ones. It does not say which of the two is to
blame, the invariant or the writer.

In this run 70 of the 71 guesses for `reachable::mc` were not looked at, by a fault of the driver: a new function moved the places of
the predicates, and the two certificates did not agree. The second run has that repaired and looked at all 71.

| Run | Policy | Won | What changed |
|---|---|---|---|
| [first](https://github.com/vrai-lang/vrai/actions/runs/51761479111) | `c1bfc140a99439ee` | **1** of 7 that could be won | |
| [second](https://github.com/vrai-lang/vrai/actions/runs/51763672138) | `a8b5f10bbc3c12df` | 1 of 7 | the fault of the driver. No rule and no number |
| [third](https://github.com/vrai-lang/vrai/actions/runs/51766092966) | `9a1225230f17c64e` | 1 of 14 | step properties have a route, which adds 7 requests. No rule and no number |
| [fourth](https://github.com/vrai-lang/vrai/actions/runs/51769657795) | `b869775863a0d858` | 1 of 14 | how the driver tells faults from failed guesses, after the review of #723. No rule and no number |
| [fifth](https://github.com/vrai-lang/vrai/actions/runs/51774736011) | `5eb8059458949e82` | 1 of 14, and `reachable::mc` as **development evidence** | the rule for a growing set fires, see below. No number |

The digest binds the whole driver, so it changes with every repair of it. `policy.py`, `terms.py` and `syntax.py` are the same files in the
second, third and fourth run. In the third and fourth, each request has the same outcome, blame, number of guesses and detail.

### First look at the 7 with step properties: 0 of 7

They ran for the first time in the third run (`65fbc9b38`), with the rules of the first. All stop at safety, so no rank was looked for.

| Requests | Result | Invariant | Region, rank, helper | Why it stayed open |
|---|---|---|---|---|
| `coffee_can` (3) | open | missing | not looked for | safety: the source declares no invariant. From 100 black and 2 white beans, more than `init` allows, a step gives 101 black ones |
| `ddmin` (4) | open | missing | not looked for | safety: 120 CPU s used up. This does not say whether the declared invariants are enough |

### A rule that never fired in the first four runs

`terms.py` says that `f: self.f | e` suggests how many elements are not in `self.f`. It looked for an operator `BitOr`, and the syntax tree calls it
`Union`, so the rule gave no guess in the runs one to four. It was repaired after its failure on `reachable::mc` had been seen. So whatever it
adds to a later run is development evidence and no clean result.

That is `reachable::mc`, won in the fifth run at the 72nd guess with `16 * (nodes not marked) + nodes to visit`. Its invariant is declared. The
region, the rank and the helper are guessed. No other request changed.

## The policy

Every number is in `policy.py`, the same for each request, and `DIGEST` binds the files that decide.

1. The declared invariants, as they are.
2. Try an immediate proof first. Every start, or every triggering state for a recurring obligation, must
   already be at the goal if its premise holds. Otherwise try ranks over the whole invariant.
3. The rank is zero, then each quantity that the guards and updates suggest, then sums of two of them (`terms.py` has the rules). With the
   weight 16 the sum is an ordered pair: the second quantity may rise by up to 15 when the first one falls.
4. For each rank, the helper is each clause of the fairness.

No state is listed or sampled by the rank search. `propose.py` says what each `blame` means.

For a companion `p ==> always(q)`, [ProgressGuardHint.lean](../ProgressGuardHint.lean) looks for a separate
invariant. It follows `init` symbolically, splits on `p`, and records possible values of each state component
independently on the qualifying branches. It follows `next` on this product, widening each component until they
stop changing. A finite component can gain values. An integer can keep a single constant or widen to the original
domain. This forgets correlations and can lose a proof. Only a fresh check of the start, step and goal certificates
can establish the result.

## With invariants from the proposer

Safety stops most requests before a rank is looked for. `proposed.py` is the same search, but where the declared invariants are not enough it
asks the proposer of `v11_sym/auto`. That gives invariants and a split of the state, and the ranks are looked for with those. The step
properties have to be covered, as before.

This runs on the ten requests of the 14 that stop at safety: `coffee_can` (3), `ddmin` (4), `binary_search`, `span_tree` and `span_tree_test`.
The proposer or its author had seen the first eight before it was measured, and the failures of all ten have been read here. Each result is
**development evidence** and none is a clean one.

**The proposer alone**, at `cdcbc7d37`, where it was frozen ([hosted](https://github.com/vrai-lang/vrai/actions/runs/51778507734), policy `f28a1b87135e5e89`):

| Requests | Outcome | Scope | Why |
|---|---|---|---|
| `coffee_can` (3) | safe | projected: without fairness and properties. The step properties are covered | two invariants from the init rule: at least 1 bean and at most `MAX_BEAN_COUNT` |
| `ddmin` (4) | open | | one call of the writer reached its 60 CPU s. It had the endless loop described under Next, also with the split of the proposer |
| `binary_search::five_values` | open | | the start does not fit the cells of the state |

**Expected of the search with it**, written before its first hosted run: 0 of 8. In `coffee_can` the first property should get a rank, and the
second should not. It says which color the last bean has if the number of white beans is even, and which if it is odd. The region is the
whole invariant, so it also has the states of the other case, where the goal never comes. That needs a smaller region and no other rank.

**Found: 0 of 8**, for the expected reasons ([hosted](https://github.com/vrai-lang/vrai/actions/runs/51780083064), `bd34ed061`, policy `d7d22db492f6dd8c`, with
the frozen proposer). `proposed.tsv` has every row.

**Expected of `span_tree::five_nodes` and `span_tree_test::four_nodes`**, written before their first run with the proposer: both stay open at
safety. Their state where nothing can change has to be a spanning tree, which needs a relation between the distance of a node and that of
its `mom`. And the writer was stuck at the domain of the choice of a distance, which an invariant does not repair.

**All ten with the merged proposer: safety for 3, and 0 of 10 won** ([hosted](https://github.com/vrai-lang/vrai/actions/runs/51788960567), `adc54bfe6`, policy `94df5af1f9a49925`,
proposer `9582f23a355bab72`):

| Requests | Safety | First reason to stop | What is missing |
|---|---|---|---|
| `coffee_can` (3) | proposed: at least 1 bean and at most `MAX_BEAN_COUNT`, both from the init rule | enabledness, after 3 guesses. The first property has a rank, the second has none | a region for each case of the second property |
| `ddmin` (4) | open | the start: `best` holds 0, and the writer has cells for integers from 1 | a cell for 0. No rule of the proposer |
| `binary_search::five_values` | open | the start: the proposer splits with `seq=4`, the longest sequence among the 513 states that it sampled. The source has sequences of up to 8 | the length from the source and not from the states seen |
| `span_tree::five_nodes`, `span_tree_test::four_nodes` | open | a step: the writer is stuck at the choice of a distance from a range whose two ends are parts of the state. Then the proposer adds clauses until its 120 CPU s are used up | a split for such a choice. No upper bound for `dist` is known where it stops. Whether one is enough was not tried |

"Safety" here means that the certificate writer closed it. This search asks the kernel only when there is a rank, and none of these has one. For `coffee_can` the kernel did check the same claim with the frozen proposer, see above. A
[run](https://github.com/vrai-lang/vrai/actions/runs/51786082650) before the repair of the writer (`64a2fbb66`, policy `487c54b9ecd18253`) gave the same for all but `ddmin`, which used up its time there.
A [later run](https://github.com/vrai-lang/vrai/actions/runs/51791636185) (`023408983`, policy `82298557c6833c8a`, proposer `0938fe185646d687`) gave the same for all ten. Main's faster
writer and a repair of the driver had changed both digests. No rule and no number changed.

## Conditional properties beyond the search limit

On `a3505ae60`, four large requests that combine eventualities with other temporal obligations stopped at the
progress reader. In a separate safety probe, the automatic proposer (`38fe1f269bf1f7fd`) supplied an invariant
for only `cf1s_folklore::four_procs`. The writer could check the action and the atoms but had no rule for the
first conditional invariant.

With the same safety proposer, `just proposed` now proves the full request in one guess (policy
`a2d1cacf97aee0cd`). On the starts satisfying the first premise the second invariant preserves the allowed
statuses. On the starts satisfying the other premise the eventuality holds immediately. This proof does not
require a rank. Fair continuation and absence of faults are still checked. Spock agreed after visiting 2,057,174
states. No property, invariant or proof was supplied by hand. This is development evidence only.

## Controls

`controls.py` has two models that the policy must win, and breaks each in three places: no fairness, fairness only of an action that
helps nobody, and a step that raises the rank. The same policy must find nothing, and the kernel proves that the source has no claim.
It also changes every name and the path of the two models and asks for the same guesses. They were written for this, so they are
no evidence of coverage.

`rules.spock` has a small model for each rule of `terms.py` and for each weight of a pair. The rule has to suggest the quantity that the
model names, and the search has to end with it. The writer decides that, without the kernel. Each row of the table in `terms.py` has to
have a model there.

Three more are about the driver. A source that cannot be read is an open row, and the requests after it still run. A file that an earlier
attempt left says nothing about the next one. A duty that had its measure and fails again is a fault of the writer and no failed guess.

```
just auto BUILD OUT LEAN DUMP WRITER [PATH.spock::model ...]
just auto-controls BUILD OUT LEAN DUMP WRITER
just proposed BUILD OUT LEAN DUMP WRITER [PATH.spock::model ...]
```

`just auto-controls` includes a dispatch label that disappears in transit. An intact parcel with the label at dispatch
must stay intact, and the delivery itself needs weak fairness. Losing the guarantee after the label disappears, a
wrong label at dispatch, or asking for damage that never comes must give fair counterexamples. Replaying the
conditional goal on the whole invariant must fail in the kernel.

`proposed.py` starts with controls of its own on `controls/short.spock`, whose declared invariants are not enough. It is open without the
proposer and won with it. Without fairness it is not, and the kernel proves that the source has no claim. A proposal with a bound that a
start breaks gets no proof.

These run in `..`. Hosted they are the suites `progress_auto`, which measures and passes if it ran, and `progress_auto_controls`.

## Next

- Safety stops 12 of the 15 before a rank is looked for. The invariants of `v11_sym/auto` can come in here, but a domain that the writer cannot
  follow and a time limit are not repaired by an invariant.
- `cat` lacks a rank and not a smaller region. Every guess fails on a step from a state that is itself a start and not at the goal, and the
  region has to hold each of those: in `cat` every state is a start. No quantity there exceeds 6, so the weight 16 already tried every ordered
  pair of them.
- `ddmin` does not need more time. Its `best` starts as `[0, 1, 2, 3]`, and the certificate writer has cells only for the integers 1 to 8 in a
  sequence, so the start does not fit. The writer asked for ever whether 0 is at least 1, until `landing` in `v11_sym/SymHint.lean` was
  repaired. Now it stops there. A cell for 0 would change existing certificates, so there is none for now.
- `coffee_can` needs what `init` requires, said of the state. The proposer of `v11_sym/auto` suggests that.
