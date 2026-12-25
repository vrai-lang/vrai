# Properties of the past, and deadlines (experimental)

`TemporalStatementV11` calls two shapes of `properties` unsupported. This directory judges them, beside that check and
through its reader, its evaluator and its audit:

- `always(p)`, with `once`, `historically`, `since` and `prev_distinct` in `p`;
- `within(k) { leads_to(p, q) }`, where `p` and `q` are about one state.

**The results for the corpus are finite proofs over enumerated states.** Each proof lists every state that the model reaches, and for
the past every history that reaches it. The kernel checks that list. So a result is about the model with its constants, such as
`within(2)` and `FAST_TRACK = false`, and none is a general proof for other constants or for models of any size.

[The CLI](../cli/README.md) proves the same models by itself, from the source alone, and says `finite` for each. This directory has the
meaning, the checker and its controls.

## Meaning

[`V11Past.lean`](V11Past.lean) has it, and [`PastStatementV11.lean`](../statement_v11/PastStatementV11.lean) is the claim.

- The past of a place is every earlier place of the same behavior, and the place itself. Two behaviors that meet in one state
  keep their own pasts.
- `prev_distinct(p)` asks `p` of the last state that was another one. A step that rebuilds the state makes no previous state.
- A deadline counts the steps that change the state. A stutter costs nothing.
- A deadline is about the behaviors that go on (`Program.Progresses`), as in the Rust engine. Waiting forever breaks none.
  A dead end before the goal breaks every one.
- Every predicate must have a value in every reachable state, also where a guard is false.
- `expect` stays an omission in every claim (`expect_retained`). It is evidence for nothing.

Only what `answers` calls unsupported is read again, and only without a constraint, a symmetry and a clause of fairness.
An older outcome is exactly the older claim (`claim_older`).

## Certificates

[`V11PastCert.lean`](V11PastCert.lean) checks them. `V11PastSearch.lean` proposes them and is trusted for nothing.

| Outcome | Certificate |
| --- | --- |
| The past holds | For each state every history that reaches it, with one bit for each part of the formula (`recalls`) |
| A deadline holds | At most how many changes are left at each state, and the bound that this is for (`dues`) |
| Either fails | A lasso and the place where it does (`brokenP`) |

## Results

[`V11PastTargets.lean`](V11PastTargets.lean) has 11 models with 14 requests: 5 Full and 6 refuted. All are finite: the largest has
24 states.

| Model | Requests | Claim |
| --- | --- | --- |
| `lease_deadline::two_changes` | `within(2)` | Full |
| `lease_deadline::one_change` | `within(1)` | refuted, `expect` open |
| `signed_release::reviewed_release` | `once` | Full |
| `signed_release::unsigned_release` | `once` | refuted, `expect` open |
| `shipping_history::signed_orders` | `once` | Full |
| `shipping_history::missing_signoff` | `once` | refuted, `expect` open |
| `history_idioms::clean_native` | `once`, `historically`, `since`, `prev_distinct` | Full |
| `history_idioms::unhold_ship_native` | `prev_distinct` | Full |
| `history_idioms::skip_native` | `since` | refuted, `expect` open |
| `history_idioms::revise_ready_native` | `historically` | refuted, `expect` open |
| `history_idioms::ship_held_native` | `prev_distinct` | refuted, `expect` open |

No model of the corpus sets such a property beside one that `TemporalStatementV11` judges.
[`V11PastMixed.lean`](V11PastMixed.lean) proves both kinds in one claim, `.holds ks ps` with neither list empty, for
`kept` of [`mixed.spock`](controls/mixed.spock), and shows that the claim is not Full without the older one.

## Controls

`just controls` breaks one place at a time.

- **Certificates** ([`V11PastControls.lean`](V11PastControls.lean)): the two histories of `unsigned_release` at Queued merged
  into one, a stutter read as a change, a missing state, the certificate of another request, a bound of 2 where the source
  says 1. `merging_is_unsound` shows that a checker which merges histories accepts a property that is false.
- **Sources** (`SOURCES` in [`controls.py`](controls.py)): the bound, a dead end, a cycle, swapped sides, a fault under a
  false guard, a missing or wrong `expect`, and forms that must stay open.
- **Rules** (`RULES` there): one change of the meaning or the checker, after which its soundness proof must not compile.

## Running it

`just build`, then `just prove` and `just controls`. On GitHub they are the suites `past` and `past_controls` of
`f0-proofs.yml`. Each push to main that changes the proofs runs them, and
`just hosted <branch> "past past_controls"` in [`v11_sym`](../v11_sym/README.md) does so by hand.

## What is missing

- A general proof. No result here holds for every size of a model.
- In the CLI, these properties in a model with handlers, generic functions or imports, or beside a fair refinement that is decided.
- Bounded formulas of branching time, `previously`, `weak_previously`, and these properties under a fairness, a constraint
  or a symmetry. They stay open.
- A comparison with the Rust engine in these suites. The CLI has one: its binary withholds a result that the engine contradicts.
