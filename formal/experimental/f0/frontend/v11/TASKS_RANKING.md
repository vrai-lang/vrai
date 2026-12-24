# Rankings: the interface of 16R

Branch `codex/fe-w16-r-rankings`, from `d89657cd6`. **Not independently reviewed.** The claim is unsigned and inactive.

`rankings`, `properties` and `fairness` were settings that every v1.1 claim left out. This lane proves one entry of
`rankings`: that the ranking proves the `leads_to` which it names, under the model's weak fairness (F0017 §7). It changes
no file of another lane.

| File | What it is |
|---|---|
| `V11Ranking.lean` | The source reading, the behaviors, the obligations, and the proof that they are enough. Part of the statement. |
| `../statement_v11/RankingStatementV11.lean` | The claim. Its files are listed in `p1_ranking.json`, unsigned. |
| `../v11_rank/RankSym.lean` | The symbolic checks, their soundness, `Sym.live` and the reader `ranked%` |
| `../v11_rank/RankAudit.lean` | `auditRank`: all of `auditSym`, and that a root goes through every check here |
| `../v11_rank/RankRefute.lean` | `not_live`: an obligation that fails at a reachable state leaves no proof. For the controls. |
| `../v11_rank/RankHint.lean` | The untrusted writer. No proof may import it. |

## The claim

```lean
def LiveK (g : Graph) (m : String) (k : Nat) (scope : Coverage) : Prop :=
  ∃ c rs r, BoundC g m scope c ∧ rankedOf g m k = .ok (rs, r) ∧ c.Safe ∧ r.Holds c

structure Ranked.Holds (r : Ranked) (c : Context) : Prop where
  owes : r.Owes c;  leads : r.LeadsTo c;  closed : r.Closed c;  agrees : r.Agrees c
```

- A behavior is infinite, starts in an admitted start, and each step stays or is an admitted raw step.
- `Fair` asks for a state-changing step of the helper that the constraints admit. `FairRaw` asks of enabledness what the
  engine does, without the constraints. `Agrees` says that both call the same behaviors fair.
- `Closed` is machine closure: every finite behavior goes on as a fair one.
- `k` is the place in `rankings`, from 0. All else is a function of the source (`claim_fixed`), and `attachedK` says that the
  predicates, the rank and the helper are what the source names, compiled in the environment of the model.

| `Ranked.Owes` | F0017 and the engine | Checked by |
|---|---|---|
| `answers`, `runs` | well-definedness | `restRun`, `helpRun` |
| `natural` | VC 1, `Vc::Natural` | `restRun` |
| `node` | VC 2, `Vc::Node` | `restRun`, with `helpRun` for the constraints |
| `edge` | VC 3, `Vc::Edge` | `nearRun`, and `helpRun` for the descent |
| `stay` | leads-to, `Vc::Stay` | `nearRun`, on every raw step |
| `sub` | VC 5, `Closure::sub_action` | `offers`, which reads the program |
| `agree` | VC 6, `Closure::agree` | `helpRun` |

VC 0 is the shape that `rankedOf` reads. VC 4 is no obligation of its own, because an overflow is a fault and a fault is no
answer. The engine reports VC 6 and counts it in no verdict. Here it is required.

## What a claim leaves out

- It covers `fairness`. It covers `properties` only if no other property is listed, and `rankings` only if no other entry is.
- `accounted`: what the state semantics omits, the claim omits or covers. `requests_open`: every open refinement stays open.
- So `small_live`, `four` and `five` stay **projected**, on `inductive`, `rankings` and `refines`. Their ranking 0, for the fairness of
  `async_termination_detection::main`, is refused with `target`, and the kernel proves `¬ LiveK` for it. It needs a semantics of the
  mapped spec's fairness, which is not here.

One shape is read: a `leads_to` of two named predicates, one weakly fair action without binders as all of the fairness, and one
case without a guard and with one level. The general guarded lexicographic form, `strongly_fair`, `none` and several fair actions are
refused. Two rankings that may hold have no certificate: one whose helper has a step that the constraints exclude, and one
whose helper `next` does not call.

## Results

| Target | States | Obligations of the engine | CPU s | Ranking in the kernel, CPU s | Theorems, of the ranking | Peak MB |
|---|---|---|---|---|---|---|
| `ewd998::small_live`, ranking 1 | 1520618 | 1190/1190 | 105.7 | 14.7 | 29, 7 | 1569 |
| `ewd998::four`, ranking 1 | 219000000 | 1392/1392 | 324.7 | 26.6 | 70, 11 | 1758 |
| `ewd998::five`, ranking 1 | - | 1606/1606 | 1468.5 | 53.5 | 468, 32 | 1286 |

- Each proves `State::liveness`, `leads_to(State::termination, State::termination_detected)`, by `round() * N + token.pos` and
  `State::system`. CPU time includes the safety half, which is proved again. The machine was busy: alone, `small_live` took 80.1 s and
  `four` 254.5 s.
- The engine counts the refinement and its fairness too, so its numbers are not those of this claim. F0017 records 1133 for
  `small_live`. This tree gives 1190, also with `agree`.
- `ewd998::six` has **no finished claim** and stays in `open.tsv`. The kernel accepts its ranking half, `RankCheck` in 32 theorems
  and 78.1 CPU s, with the certificate that the writer gave. That half says nothing without the invariant. 15S proved the
  invariant in 2,938.8 CPU s, over the limit of 30 CPU minutes, and here that part was stopped before its end. The engine: 1808/1808.

## Controls

`controls.py`: 44 passed.

| | |
|---|---|
| 6 rankings that hold | `finishes`, `fenced` (a constraint), `gated` (a step constraint) and `halves` (a quotient) are Full. Both rankings of `two` are projected. |
| 9 broken small models | `stalled`: node. `losing`: **stay**. `refilling`, `level`, `idle`: edge. `below`: natural. `huge` (overflow): natural, edge. `excluded`: node, agree. `stranger`: sub. |
| 7 broken `small_live` | A node that wakes up after termination: **stay**. A token that stops: node. No `round()`: edge. Overflow: natural. Progress excluded: agree. The environment as helper: node. A larger region: edge. |
| 5 refused readings | wrong helper, strong fairness, two levels, no such ranking, the ranking of the refined spec |
| 17 broken proofs | 5 claims, 6 sources and tables, 3 certificates, 3 roots that the audit refuses |

For each of the 16 broken models the writer gives up, and the kernel follows a path from a start to the obligation and proves
`¬ LiveK`. For the small ones a search of all reachable states finds these obligations and no others, and `spock prove` says the
same. With the environment as helper the engine's solver runs out of time at the node rule, so there it says `unknown`.
`¬ LiveK` says that this ranking proves nothing. It does not refute the property.

## Commands

```
cd ../v11_rank
just build BUILD LEAN
just native-safety BUILD NATIVE LEAN        # NATIVE/symhint
just native BUILD NATIVE LEAN               # NATIVE/rankhint
just controls BUILD OUT LEAN DUMP SYMHINT RANKHINT SPOCK
just prove BUILD OUT LEAN DUMP SYMHINT RANKHINT
just p1 BUILD
```

## For the review

- `V11Ranking`: do `Behavior`, `Fair`, `LeadsTo` and `Closed` say what F0017 §7 means? Then `rankingsOf`, `rankSource`, `Owes.leads`,
  `Owes.closed` and `Owes.agrees`.
- `RankingStatementV11`: `covered` clears `fairness` because the claim is about fair behaviors and has their machine closure.
- `RankSym`: `near_means`, `down_means`, `rest_means`, `offers_sound` and `owes`.

## For the integration

- New modules, in this order: `V11Ranking` after `V11Refine`, `RankingStatementV11` after `StepStatementV11`, `RankSym` after `SymEdge`,
  `RankAudit` after `SymAudit`. `RankHint` and `RankRefute` are not part of a proof. `cache_build.py`, `cli/check.py`, `Release.lean`
  and `v11/p1.py` know none of them yet. `rankNeeds` has the names for a release audit.
- `v11/p1.py` does not check `p1_ranking.json`. `just p1` does.
- The step properties and the refinements of a model with a ranking are not in this claim. A root for both needs one hint table
  for two linked tables, as `Hint.steps` has room for one.
- The temporal lanes have their own behaviors. This one uses none of their modules, so the definitions have to be compared.
