# slean in the proof path, and 8000 MB for a process

Branch `codex/slean-proof-path`, from `292fb8fc3`. **Not independently reviewed.** How it works is in
[README.md](README.md#with-slean). This page has the figures.

## The answer

- **slean does not make a proof that counts cheaper.** On the pieces of the 16 heavy targets it takes 3,660 CPU s and stock Lean
  5,842, so it is 1.60 times as fast. But stock Lean checks them all again. All 24 targets cost 6,964 CPU s with stock Lean
  alone and 10,624 with slean first, which is 1.53 times as much.
- **No other check by stock Lean is cheaper.** `leanchecker` on what slean wrote took 35.7 CPU s for `Start0` of
  `three_thousand_beans` and 23.2 for `Table0`. Compiling them took 32.1 and 22.4.
- **The only gain is an earlier answer**, or a run whose result does not count until stock Lean has run elsewhere. There is no
  such mode: every `safe` here is from stock Lean.
- **The new cap decides no new model.** No model was open because of the 2000 MB. But slean needs it: its peak passes 2000 MB in
  7 of the targets, and stock Lean's in none.

## Cost by target

CPU seconds, 4 processes at a time, at a load average between 30 and 215 on 16 cores. Use the ratios: stock Lean took 1.1 to
2.1 times the CPU time that `results.tsv` had for the same targets. "Stock alone" is the whole run without slean, with the writer.

| Target | Pieces, slean | Pieces, stock | Faster by | Stock alone | With both | Peak MB, slean | Peak MB, stock |
|---|---|---|---|---|---|---|---|
| `chameneos::four` | 27.0 | 52.4 | 1.94 | 59.1 | 86.1 | 2329 | 1194 |
| `simple_regular::eight` | 24.1 | 45.0 | 1.87 | 51.9 | 76.0 | 1837 | 938 |
| `ewd998::small` | 54.6 | 68.4 | 1.25 | 81.2 | 135.8 | 1684 | 1570 |
| `ewd998::small_live` | 54.2 | 66.6 | 1.23 | 79.3 | 133.5 | 1681 | 1570 |
| `ewd998::four` | 185.0 | 276.1 | 1.49 | 296.5 | 481.5 | 1776 | 1760 |
| `ewd998::five` | 1074.5 | 1407.6 | 1.31 | 1500.5 | 2575.1 | 1544 | 1286 |
| `bakery::two_procs` | 174.5 | 221.1 | 1.27 | 231.8 | 406.3 | 1711 | 1483 |
| `voucher_transaction::redeem` | 204.7 | 448.4 | 2.19 | 465.3 | 670.0 | 2103 | 1297 |
| `voucher_transaction::cancel` | 213.4 | 456.2 | 2.14 | 473.7 | 687.1 | 2009 | 1297 |
| `voucher_transaction::transfer` | 195.8 | 405.7 | 2.07 | 423.1 | 618.9 | 2125 | 1294 |
| `nbacc_ray97::two` | 101.9 | 201.2 | 1.97 | 218.0 | 319.9 | 1590 | 1139 |
| `voucher_transaction::issue` | 230.5 | 482.9 | 2.10 | 510.0 | 740.5 | 2046 | 1313 |
| `coffee_can::three_thousand_beans` | 17.3 | 61.0 | 3.52 | 71.8 | 89.1 | 1585 | 989 |
| `barriers::six` | 328.8 | 600.7 | 1.83 | 754.2 | 1083.0 | 2254 | 1487 |
| `readers_writers::three` | 609.2 | 780.0 | 1.28 | 822.3 | 1431.6 | 2547 | 1681 |
| `binary_search::five_values` | 163.9 | 268.7 | 1.64 | 812.0 | 975.9 | 1844 | 1044 |
| `ewd998::six` (open.tsv) | 1778.4 | 2751.8 | 1.55 | 3027.6 | 4805.9 | 1780 | 1889 |

Wall time was 8,738 s for the 24 targets and 2,145 s for `ewd998::six`, with both compilers.

The gain grows with the work in one process. These are the pieces of the 24 targets:

| Stock CPU s of the process | Processes | slean is faster by |
|---|---|---|
| below 1 | 54 | 0.41 |
| 1 to 2 | 151 | 0.85 |
| 2 to 3 | 314 | 1.11 |
| 3 to 5 | 312 | 1.45 |
| 5 to 10 | 163 | 1.72 |
| 10 to 20 | 141 | 2.15 |
| above 20 | 7 | 2.73 |

So the eight light targets are left to stock Lean. With slean, 7 of them were slower on their pieces, and `simple::eight` saved 4 s.
Their rows in `results.tsv` are from a run of their own with this rule. The other 16 are from the run above, which had slean
for all 24. Outcome, scope and sizes of all 24 are as they were before.

## Models that memory stopped

| Model | Now |
|---|---|
| `ewd998::six` | Safe within its constraint, by stock Lean, with an audited root. 3,028 CPU s, so still over the 30 CPU minutes and still in `open.tsv`. It took 1,889 MB, so the old cap was not in its way |
| `boulanger::three_procs` | Open. The writer was stopped at 1,800 s of wall time, with 893 CPU s and 66 MB. No Lean ran |

Three rows of the ledger do say `kernel memory`. They are proofs by states of `../v11`, whose cap was 12,000 MB already. Each still
ends so there. `Data` of each, compiled alone:

| Model | slean, 8000 MB | Stock, 32,000 MB | slean, 32,000 MB |
|---|---|---|---|
| `yo_yo_pruning::all_graphs` | memory | memory | accepted, peak 25,295 MB |
| `least_circular_substring::medium` | memory | memory | accepted, peak 18,520 MB |
| `ewd998::six` | recursion depth and memory | recursion depth and memory | recursion depth |

What slean accepts there does not count, because stock Lean does not. **A higher cap is not the way to load these.** `Data` has one
theorem that lists every start. `AroundC` of `../v11_cert/V11Load.lean`, which this lane uses, says how a model loads for any run
of `init`. Stock Lean at 8000 MB, one process at a time:

| Model | `AroundC` and the scope, CPU s | Peak MB |
|---|---|---|
| `ewd998::six` | 5.2 | 1,275 |
| `least_circular_substring::medium` | 2.6 | 809 |
| `yo_yo_pruning::all_graphs` | 4.4 | 997 |

The axioms are `propext`, `Classical.choice` and `Quot.sound`. With another `next`, another start action or the other deadlock
setting, each of the three is refused. This is no verdict, and it does not say which starts there are or how many, so the rows of
the ledger stay as they are. What such a row may say is open.

All three have more states than the 2,000 that a proof by states may replay, so they need an induction. `ewd998::six` has one.
For the other two the writer was tried with the invariants of the model and no hint. It stops at once, with `no skeleton for
s.incoming[0]` (`all_graphs`) and `no skeleton for s.b` (`medium`). They need a hint, not memory.

In `cli/corpus.tsv`, `bcast_byz::no_bcast` and `inner_serial::mc` have `resource limit` under a cap of 8,192 MB, so this change does not reach them. They were not run again.

## Memory

- Raised to 8000 MB: `prove.py` (from 2000), `finite.py`, and the library build and the controls of `../v11` (from 6000).
- Not changed: 12,000 MB in the provers of `../v11` and `../v11_cert`. `cli/check.py` has 8,192 for a job and 4,096 for the
  library, whose needs are known.
- A hosted runner (`ubuntu-latest`) has 4 cores and 15 GiB in all, by `free -g` in the logs of `spock-perf` (2026-12-20) and
  `effects-eval` (2026-12-13). One process at the cap fits, and two do not. Four at the peaks above do, at 7 GB with stock Lean.
- `-M` counts the library files that Lean maps, about 375 MB here: a small file with 87 MB of its own is refused at `-M400` and
  passes at `-M500`. So a cap leaves that much less for the proof.
- On a hosted runner `ewd998::six` peaked at 2,079 MB, over the old cap, and `ewd998::four` at 1,979 MB. On the Mac they took
  1,889 and 1,760 MB with stock Lean.

## Controls

`just recheck`, with a real slean: 9 of 9. Three changes to `prove.py` were each caught by it: using what slean wrote instead of
compiling again, ignoring a failure of slean, and taking slean for stock Lean. With the first, the false claim came out
as `safe` with an audited root.

## Hosted run

[Run 51695196389](https://github.com/vrai-lang/vrai/actions/runs/51695196389) of `f0-proofs.yml`, on `512b3d5ac`, with stock Lean
only. It passed, in 14 minutes:

| Item | CPU s | Peak MB | Result |
|---|---|---|---|
| `ewd998::four` | 261 | 1,979 | safe, as the ledger says |
| `ewd998::six`, in 4 shares | 3,458 | 2,079 | safe within its constraint, audited root. Its longest steps in a row took 487 s |
| `toy` | 5 | 788 | both roots audited |
| `controls` | 52 | 946 | 326 passed |
| `mutants` | 643 | 1,384 | 5 mutants refused and replayed, 16 checks |
| `recheck` | 13 | 758 | 7 passed, with stand-ins for slean |

The assembly of `ewd998::six` imports `.olean` files from other jobs of the run, which Lean does not check again.

## Checks

- Run on this branch, all passing: `prove` on the 24 targets, `weak` (2), `diagnose` (9), `edges` (25), `refines` (42),
  `constraints` (21), `recheck` (9), `../v11` `controls` (532), `pins`, `pins-test` and `p1`, and `../ledger` `check`.
- Run on a hosted runner: the table above.
- Not run: `../v11/controls/*`, whose caps changed and which `f0-proofs.yml` does not have, `cli/exercise.py` and the corpus. The
  other 23 targets were not run on a hosted runner from this branch. slean was tried on macOS only.
- slean is 1.12.0 (`6bf1f8ea245d`), the binary of `.codex-fleet/SLEAN_BENCHMARK.md`.
