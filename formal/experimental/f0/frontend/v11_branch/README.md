# Properties of branching time (experimental)

`TemporalStatementV11` and `PastStatementV11` call every property of branching time unsupported. This directory judges the plain
ones, beside those checks and through their reader, evaluator and audit: `possibly`, `always_branch`, `inevitably`,
`potentially_always` and `possibly_next` over a formula about one state, and Boolean combinations of those.

**The results are finite proofs over enumerated states.** Each proof lists every state that the model reaches, and the kernel checks
that list. [The CLI](../cli/README.md) gives the same claims from a source alone, under `branching`.

## Meaning

[`V11Branch.lean`](V11Branch.lean) has it, and [`BranchStatementV11.lean`](../statement_v11/BranchStatementV11.lean) is the claim.

| Operator | At a state |
| --- | --- |
| `possibly(p)` | Some run from it reaches `p`, or it is there already |
| `always_branch(p)` | `p` is true all along every run |
| `inevitably(p)` | Every run reaches `p` |
| `potentially_always(p)` | `p` is true all along some run |
| `possibly_next(p)` | Some step goes to another state where `p` is true |

- A property holds if it is true at **every** initial state.
- A run goes on (`Program.Progresses`): it changes the state again and again, or stays where no step changes it. So a model does
  not wait where it could move, and a dead end is a run. `Branch.possibly_iff` says that `possibly` is plain reachability, for
  which this makes no difference.
- A step that rebuilds the state is no step to another one.
- `always(p)` beside a branching operator means `always_branch(p)`, as in the Rust lowering.
- Every predicate must have a value in every reachable state, also for a refutation. The engine asks for them first too.
- `expect` stays an omission in every claim (`expect_retained`). It is evidence for nothing.

Only what both older readers leave open is read again, and only without a constraint, a symmetry and a clause of fairness. An older
outcome is exactly the older claim (`claim_older`).

## Certificates

[`V11BranchCert.lean`](V11BranchCert.lean) checks them. `V11BranchSearch.lean` proposes them and is trusted for nothing.

For each operator, a state has a number if the operator reaches its goal from there, and the number goes down on the way. A state
without one must be neither the goal nor have a step that gives it one. So one certificate decides the formula at every state,
true or false (`Branch.value_iff`), and the same rules serve a proof and a refutation.

What a refutation shows is what the engine shows:

| The property | Shown by |
| --- | --- |
| `always_branch(p)` | A path from a start to a state without `p` |
| `inevitably(p)` | A run from a start that goes on and never reaches `p` |
| Any other | The start where it is false. No single run shows that a goal cannot be reached, so the list of all states does |

## Results

[`V11BranchTargets.lean`](V11BranchTargets.lean) has the 4 models of the corpus with a plain property, one request each.

| Model | Request | Claim |
| --- | --- | --- |
| `recovery_routes::can_wait_forever` | `potentially_always` | Full |
| `recovery_routes::recovery_not_inevitable` | `inevitably` | refuted, `expect` open |
| `fair_recovery::ordinary` | `possibly` | Full |
| `recovery_choices::may_retry_forever` | `inevitably` | refuted, `expect` open |

[`V11BranchPlain.lean`](V11BranchPlain.lean) has the 13 models of [`plain.spock`](controls/plain.spock), one for each operator and
outcome, and the 3 of [`mixed.spock`](controls/mixed.spock). There one claim has a property of each of the three readers.
`just engine` asks the Rust engine about the same models. Each states with `expect` what it should say.

## Controls

`just controls` breaks one place at a time.

- **Certificates** ([`V11BranchControls.lean`](V11BranchControls.lean)): a missing state, numbers that do not go down, a number at a
  dead end, the certificate of another request, a run that waits where it could move, a path that ends too early, a start where the
  formula is true.
- **Sources** (`SOURCES` in [`controls.py`](controls.py)): a way opened or closed, a dead end, a wait, each operator in place of
  another, a fault in a predicate, a missing or wrong `expect`, and forms that must stay open.
- **Reading** (`READINGS` there): a reader that takes one operator for another, or reads one inside another.
- **Rules** (`RULES` there): one change of the meaning or the checker, after which its soundness proof must not compile.

## Running it

`just build`, then `just prove` and `just controls`. On GitHub they are the suites `branch` and `branch_controls` of `f0-proofs.yml`:
`just hosted <branch> "branch branch_controls"` in [`v11_sym`](../v11_sym/README.md).

## What is missing

- An operator inside another one, `within(k)` around one, and `possibly_fair`. `Branch.At` says what nesting means, but the reader
  turns it away.
- These properties under a constraint or a symmetry, which the engine refuses as well. Under a fairness the engine has
  `possibly_fair` alone.
- A source with `refines` or an import that names one of these operators, or one of the past. `V11Link` does not know the names and
  refuses the whole model, its states too. No model of the corpus has both. The rule for a failure beside refinements is in place,
  and only the tests of the binary have one.
- Probability. Its operators need another meaning than this one: which choices are random is not in the set of steps.
- A general proof. No result here holds for every size of a model.
