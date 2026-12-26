# Checking Boolean maps returned by an action

The experimental source checker now verifies `game_of_life::four_by_four` by induction. This is one new CLI result among the [six requests left unverified after replay](2026-12-26-replay-cost.md). It earns no new general proof credit.

## Where the cases came from

I compared the two large symbolic trees still open after the loader fix in [#959](https://github.com/vrai-lang/vrai/pull/959). The broadcast step had 47,009 successful leaves and 184,992 disabled branches. Game of Life had 65,536 successful leaves, one per setting of 16 input bits. The finite refinement checks had the highest recorded CPU use overall. This change addresses the largest expansion of successful symbolic returns.

In Game of Life even the live-neighbour count asked for a new mark on a Boolean input. Reusing that bit as its own indicator makes an interior count a sum of eight bits. The truth of the comparison against that count can still vary. The source requires a Boolean result at each key, so proving that each computation succeeds suffices. The [checker argument](../../formal/experimental/f0/frontend/v11_sym/README.md#checking-a-returned-map-one-key-at-a-time) explains why the resulting map and the non-deadlock witness are sound.

## Measurements

The declared checks below use `cli/check.py` with Lean 4.37.0 and the hosted 8,000 MB cap. They use the source declarations alone, without the automatic proposer. Game of Life declares the grid type. The independent CLI exercise `tabulated_return` declares a 16-switch bank and requires the successor to retain all 16 keys. Both have 65,536 initial states. Each comparison preserves the input graph, invariant and start certificate. Only the step and its division into pieces change.

| Input | Certificate bytes before → after | Step pieces | Source-state pieces | Replay CPU s after | Replay peak MB after |
|---|---:|---:|---:|---:|---:|
| Game of Life | 14,669,326 → 2,589 | 2,048 → 1 | 2,048 → 1 | 6.92 | 1,161 |
| Switch bank (test) | 14,543,410 → 1,601 | 2,048 → 1 | 2,048 → 1 | 3.60 | 553 |

On the same Mac, #959 (`d4df24195`) exhausted memory checking just the middle Game of Life step piece, group 32, parts [0, 1). The kernel reported excessive memory consumption after 39.41 CPU seconds at 8,000 MB. The entire new step check took 3.55 CPU seconds. This was a single old piece compared with all of the new step, so the old measurement is a lower bound on replay work.

I stopped the switch-bank baseline after sampling its first 64 source-state pieces. Those alone used 194.94 CPU seconds. There is no whole-run timing or verdict for that test on #959.

Each new proof took six replay processes on macOS and passed the CLI audit as `verified-full`. The table excludes proposal and audit. On the base, replaying the new compact certificates passes the source and start checks but the kernel rejects both `stepOwn` and `stepRun`. The CLI exercise also replays the accepted switch certificate on a source that divides by zero in one branch at one key. The kernel rejects `stepRun` before the final theorem.

## What the command reports

For Game of Life with normal automatic selection, both attempts on #959 ran out of memory on Linux (8,002 MB proposed, 8,003 MB declared). On this branch the first attempt on macOS verified the full claim in 7.02 replay CPU seconds at 1,161 MB. The audit used 1.30 more CPU seconds. These are separate observations across hosts.

The hosted comparison flags a symbolic proof missing from the ledger. The ordinary checker passed separately with 65,536 distinct states. I claim no ledger agreement. Running `auditGeneralOf` on the CLI modules gave `unclassified` for both examples. That audit flagged module contents. Its return rule also requires exact symbolic evaluation. The audits, ledger and counting rules are unchanged.

No additional result is claimed for `bcast_byz::{four,no_bcast}`, `inner_serial::mc`, `voting::three_ballots` or `vote_proof::three_acceptors`. The existing CRDT projection is separate. This was a focused check, with no full corpus rerun.
