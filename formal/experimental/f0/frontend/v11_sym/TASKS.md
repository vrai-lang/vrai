# Wave 11A: symbolic induction, handoff 1

Branch `codex/fe-w11-a-sym`, from `e72a6f24d`. Not rebased onto the Wave 11 base and not independently reviewed.

## Targets

Every one is a `SourceStatementV11.Claim` by `Sym.safe`, with no state listed. The states are the counts of an
engine, for comparison. The limits are 1,800 CPU seconds for a target and 2,000 MB for a process.

| Target | Scope | States | CPU s | Peak MB | Theorems | Certificate KB | Generated Lean lines |
|---|---|---|---|---|---|---|---|
| `voucher_transaction::redeem` | full | 4199 | 426.6 | 1294 | 198 | 465 | 463 |
| `voucher_transaction::cancel` | full | 4199 | 408.6 | 1293 | 198 | 465 | 463 |
| `voucher_transaction::transfer` | full | 4197 | 386.9 | 1290 | 196 | 457 | 461 |
| `nbacc_ray97::two` | full | 3016 | 178.8 | 1133 | 165 | 1573 | 395 |
| `fifo::three_messages` | full | 3864 | 8.4 | 600 | 5 | 24 | 95 |
| `voucher_transaction::issue`, stretch | projected | 4199 | 401.1 | 1308 | 198 | 465 | 463 |

The 12 older targets were proved again with this checker and are still `safe`. The largest is `ewd998::five`, with
793.5 CPU seconds and 1924 MB. `results.tsv` has all 18. `issue` ran by itself, the other 17 in one run.

## Generated and handwritten

- By hand for the vouchers: `templates/two_phase_commit.spock`, 18 lines without comments, once for all four models.
- By hand for `nbacc_ray97::two` and `fifo::three_messages`: no predicate. One option each (`cap=8`, `seq=3`).
- By hand for every target: one row of `targets.tsv`.
- Generated: the hint model, the certificate and the Lean files of the table.

## Hold-out: `voucher_transaction::transfer`

- The checker, writer, runner and template were committed as `96ed057c315f9e1780f8fd239493292c7e5cff87` before `transfer` was tried.
  `targets.tsv` had no row for it, and the commit message says that it had not been run.
- The only change after that was its row in `targets.tsv`. **Checker edits: none.** Template edits: none.
- The first attempt gave `safe`, Full, with one audited root: 371.2 CPU seconds, 1,290 MB.
- The SHA-256 of all `Sym*.lean`, `prove.py`, the template and the compiled writer were the same before and after,
  and again after the full run. For example `SymSound.lean` 8efb561e33fb6fea, `SymEval.lean` 05aea4fd56f0cdeb,
  template b7ee7abc40bdbd76. `git diff 96ed057c3 -- '*.lean' prove.py templates` is empty.
- The template was written with `transfer` in mind: it was known that `before()` survives a commit there. The
  hold-out shows that nothing had to be tuned after a run, not that the target was unknown.

## Checks

| Check | Result |
|---|---|
| `just controls` | 200 passed, 30 of them new, for sets and sequences |
| `just toy` | both sizes proved and audited |
| `just weak` | 2 weak hints refused |
| `just diagnose` | 9 as expected: 2 CTIs of safe models outside the full invariant, 6 template mutations, 1 unsafe model that stays `open` |
| Audits | 18 roots: `propext`, `Classical.choice`, `Quot.sound`; 0 banned constants or imports, 0 hints, 0 state sets |
| `v11/pins.py` | 33/33 inputs and 2/2 signed inventories unchanged |
| `v11/pins.py e72a6f24d formal/experimental/f0/frontend/v11_sym` | only files of this lane differ |

## Next

- Independent review of `Sv.pick` and its rules (`SymValue`, `SymEval`, `SymSound`, `SymFrame`). They are trusted.
- Rebase onto the Wave 11 base when Wave 10 lands, then run `just prove` again.
- `boulanger::three_procs` and `ewd998::six` are still open, as the README says.
