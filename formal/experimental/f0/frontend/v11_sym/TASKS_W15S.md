# Wave 15S: refinements, step constraints and quotients by symbolic induction

Branch `codex/fe-w15-s-sym`, from `bf165663b`. **Not independently reviewed.** Only files of `v11_sym/` differ.

| Commit | What |
|---|---|
| `d4ba7766e` | The rules: `SymRefine`, landings under step constraints, quotients, and the writer for all three |
| `eb0f5b7e5` | Controls against the finite route, `three_thousand_beans` as a target |
| the next one | This page, `README.md` and `results.tsv` |

## The gates

| Target | Before | Now | CPU s | Writer, CPU s | Writer, peak MB | Kernel, peak MB |
|---|---|---|---|---|---|---|
| `voucher_transaction::issue` | projected | **Full**, `refines@10` | 357.6 | 1.2 | 53 | 1310 |
| `barriers::six` | projected | **Full**, `refines@6` | 574.0 | 79.9 | 65 | 1486 |
| `coffee_can::three_thousand_beans` | open, `pin=3001` | projected, both step properties, no `pin` | 33.6 | 0.1 | 44 | 985 |

Both Full claims end in `(.Full) [] none [(⟨N, 0⟩, .selected)] [] (.safe)`: nothing left out, no constraint, one request
that is selected, and no open obligation. `three_thousand_beans` still leaves out `fairness@5` and `properties@6`.

Proof roots: `result` in the generated `Proof.lean`, by `Sym.safeR`, `Sym.safeS` or `Sym.safe`. The audit of each of the 24
targets: `axioms [propext, Classical.choice, Quot.sound], legacy 0/0, search 0/0`, `HINTS 0/0`, `closures 0`.

## New trusted code, for the review

- `SymRefine`: `two_sound` (two values into cells of one context), `Image` and `image_has`, `MapCheck.answers`, `looks`, `opens`,
  `moves`, `holds`, then `AroundR`, `boundR`, `safeR` and `safeSR`. `placings` takes the route `.finite`. No start is evaluated.
- `SymStart` and `SymInduct`: `Landing.cross`, `Landing.bar`, `landsFrom_sound`. `stepCheck` no longer asks that there are no
  step constraints. The check of the starts passes over them, because `Context.lets` judges no start by them.
- `SymEval` and `SymSound`: `Cube.quot`, `sQuot`, `quot_value`, `sQuot_agrees`. They replace the rule for halves. `Hint.quots`
  replaces `Hint.halves`.
- `SymAudit`: `refineNeeds`, and the closure theorems of the finite route for maps.

## For the integration

- **One new module**: `SymRefine`, after `SymEdge` and before `SymRead`, in `cache_build.py` (`v11-sym`) and `cli/check.py` (`GROUPS`).
  `SymHint` imports it, so without the entry both builds stop. With it in a scratch copy, `cache_build.py build --layer cli` builds all
  90 modules. The feature-enabled binary and `cli/exercise.py` were not run.
- `Release.lean` needs a list for symbolic maps beside `symbolicStepNeeds`. `refineNeeds` in `SymAudit` has the names.
- `cli/symbolic.tsv`: `issue` needs `maps=10`, `barriers::six` `marks=200 piece=600 maps=6`, `three_thousand_beans` a row with
  `edges=4`. The `pin` of the other two `coffee_can` rows can go.
- With `maps` the certificate has a list of map certificates. `prove.py` shows the pieces (`Next`, `Init`, `Seen`, `Opened`, `Moved`).

## Controls

| Recipe | Result |
|---|---|
| `controls` | 326 passed, with quotients, remainders and their faults |
| `constraints` | 21 passed: 9 models proved here and by their state sets, 8 refused, 4 certificates given to another model |
| `refines` | 42 passed: 7 models proved, 22 broken maps, gates, starts and hints refused, 13 broken proofs |
| `edges`, `diagnose`, `weak`, `toy` | 25, 9, 2 refused, both sizes proved |
| `mutants` | 5 mutants refused and replayed, 16 checks |

- Broken targets: for `issue` a projection that forgets the life cycle and a start with another image, for `barriers::six` a gate that
  closes one step early and a start on the other side. For the two steps the kernel proves that no certificate passes with
  that hint and image. For the two starts only the writer refuses.
- Shape of `ewd998`: `controls/ring.spock` has 192 starts and 342 states. It is proved here and by its states.
- With maps and step properties together (`three_steps`) the comparison is with the search and not with a finite proof.
- `tcp::two_peers` itself was not tried. `controls/tcp_opens.spock` is small and has its `State::single_active_open`.

## Stretches

- `ewd998::six`: safe within the constraint, proved and audited. 2,938.8 CPU s, 188.8 of them for the writer, peak 1,887 MB, 619
  theorems, 789 s of wall time with 8 jobs. That is over 30 CPU minutes, so it stays in `open.tsv`. Left out: `fairness@5`,
  `inductive@8`, `refines@10`, `properties@11`, `rankings@12`.
- `boulanger::three_procs`: **no proof**. The first open obligation is `stepCheck`. The starts take 2 s, and the search for the steps
  is stopped at 1,800 s without a certificate or a failure to report. The writer of `bf165663b` did not end in 25 CPU minutes and
  that of `d5fcf8d68` not in 15, so the 290 s in the old `README.md` could not be repeated.

## Checks

A cold build with `-DwarningAsError=true`, and the writer from it has the bytes of the one that made these certificates. `prove` on every
row of `targets.tsv`. `v11/pins.py`: 33/33 inputs and 2/2 inventories unchanged. `test_pins.py`: 2 tests.

## All targets with this checker

| Target | Scope | States | CPU s | Writer, CPU s | Peak MB | Theorems |
|---|---|---|---|---|---|---|
| `acp_sb::three_participants` | projected | 54944 | 10.5 | 0.0 | 1062 | 4 |
| `acp_sb::decision_reached_no_fault` | projected | 54944 | 11.7 | 0.0 | 1066 | 4 |
| `acp_sb::ac5` | projected | 54944 | 11.2 | 0.0 | 1065 | 4 |
| `stock_ledger::large` | full | 70001 | 5.3 | 0.0 | 569 | 4 |
| `chameneos::four` | full | 34534 | 45.8 | 0.4 | 1191 | 20 |
| `simple::eight` | full | - | 14.0 | 0.1 | 1004 | 8 |
| `simple_regular::eight` | full | 277726 | 35.2 | 0.4 | 936 | 28 |
| `ewd998::small` | projected | 1520618 | 61.8 | 0.5 | 1567 | 22 |
| `ewd998::small_live` | projected | 1520618 | 61.6 | 0.5 | 1566 | 22 |
| `ewd998::four` | projected | 219000000 | 213.9 | 5.4 | 1756 | 59 |
| `ewd998::five` | projected | - | 1164.1 | 46.2 | 1283 | 436 |
| `bakery::two_procs` | full | 655200 | 181.6 | 1.6 | 1482 | 65 |
| `voucher_transaction::redeem` | full | 4199 | 337.6 | 0.9 | 1296 | 198 |
| `voucher_transaction::cancel` | full | 4199 | 337.9 | 0.9 | 1294 | 198 |
| `voucher_transaction::transfer` | full | 4197 | 313.3 | 0.8 | 1290 | 196 |
| `nbacc_ray97::two` | full | 3016 | 143.1 | 0.3 | 1132 | 165 |
| `fifo::three_messages` | full | 3864 | 4.4 | 0.0 | 621 | 3 |
| `voucher_transaction::issue` | full, refinement covered | 4199 | 357.6 | 1.2 | 1310 | 225 |
| `coffee_can::hundred_beans` | projected, step properties covered | 5150 | 5.0 | 0.0 | 577 | 5 |
| `coffee_can::thousand_beans` | projected, step properties covered | 501500 | 8.7 | 0.0 | 651 | 5 |
| `coffee_can::three_thousand_beans` | projected, step properties covered | 4504500 | 33.6 | 0.1 | 985 | 5 |
| `barriers::six` | full, refinement covered | 29279 | 574.0 | 79.9 | 1486 | 296 |
| `readers_writers::three` | projected | 21527 | 719.3 | 20.5 | 1679 | 900 |
| `binary_search::five_values` | projected | 27953 | 727.4 | 422.9 | 1042 | 165 |

Six jobs at a time, beside other work on the machine.
