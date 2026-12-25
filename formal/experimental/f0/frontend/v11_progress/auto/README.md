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

## The policy

Every number is in `policy.py`, the same for each request, and `DIGEST` binds the files that decide.

1. The declared invariants, as they are.
2. The region is the whole invariant.
3. The rank is zero, then each quantity that the guards and updates suggest, then sums of two of them (`terms.py` has the rules).
4. For each rank, the helper is each clause of the fairness.

No state is listed or sampled. `propose.py` says what each `blame` means.

## Controls

`controls.py` has two models that the policy must win, and breaks each in three places: no fairness, fairness only of an action that
helps nobody, and a step that raises the rank. The same policy must find nothing, and the kernel proves that the source has no claim.
It also changes every name and the path of the two models and asks for the same guesses. They were written for this, so they are
no evidence of coverage.

```
just auto BUILD OUT LEAN DUMP WRITER [PATH.spock::model ...]
just auto-controls BUILD OUT LEAN DUMP WRITER
```

These run in `..`. Hosted they are the suites `progress_auto`, which measures and passes if it ran, and `progress_auto_controls`.

## Next

- Safety stops 5 of the 8 before a rank is looked for. The invariants of `v11_sym/auto` can come in here, but a domain that the writer cannot
  follow and a time limit are not repaired by an invariant.
- `cat` and `reachable` have a certificate for their invariant, and no guess falls on all of it. They need more quantities in one rank,
  or a region that is smaller than the invariant. This run does not tell which.
