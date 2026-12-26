# Experimental f0 replay costs, 26 December 2026

The [F0030](../F0030-proof-direction.md) symbolic checker saved 13.1% of replay CPU on a complete CRDT projection and 79% on four broadcast pieces. **No new model verdicts or counted proofs.** The CLI can now load two wide certificates that failed at compiler recursion. Both attempts spend more CPU before hitting a different limit.

[Baseline 51920697068](https://github.com/vrai-lang/vrai/actions/runs/51920697068) contains 294 requests in 20 shards. The 476 attempts embedded in the rows match the attempt logs, including retries. Nine requests had 12 unverified attempts with at least one replay process. Six requests ended unverified. An earlier projection survived one failure and finite replay recovered two others.

## Failures after replay began

CPU seconds and peak MB are the recorded replay stage alone. A second value is a second attempt. No failed attempt below reached audit. The totals omit work the driver could not log before a timeout.

| Request | Route | Processes | CPU s | Peak MB | Stop and final result |
|---|---|---:|---:|---:|---|
| `voting::three_ballots` | slots | 737 | 6,894.73 | 2,224 | 7,000 s run limit, unverified |
| `vote_proof::three_acceptors` | slots | 591 | 6,887.65 | 2,583 | 7,000 s run limit, unverified |
| `bcast_byz::four` | symbolic | 715 | 1,684.90 | 2,616 | 116.93 proposal CPU s brought the attempt past 1,800, unverified |
| `bcast_byz::no_bcast` | slots | 8 / 8 | 177.76 / 100.11 | 8,002 / 8,003 | memory, unverified |
| `inner_serial::mc` | slotsC | 6 / 6 | 124.98 / 124.50 | 1,970 / 1,970 | process timeout, unverified |
| `coffee_can::hundred_beans` | slots | 8 / 8 | 45.03 / 44.93 | 8,003 / 8,001 | memory, projected by induction. See [PR 913](https://github.com/vrai-lang/vrai/pull/913) |
| `find_highest::mc` | proposed | 16 | 17.01 | 1,478 | Part12 failed, full constrained via slotsC |
| `game_of_life::four_by_four` | symbolic | 1 | 10.26 | 1,224 | resource limit, unverified |
| `random_access_file::small` | proposed | 7 | 5.26 | 985 | Part3 failed, full via slots |

The rows identify neither the cause of the two numbered part failures nor the precise resource in Game of Life. A projection by itself is not evidence of replay failure. The voting pair accounts for 13,782.38 CPU s on the finite route. These requests check refinement maps in finite slices. This change targets the largest symbolic failure, `bcast_byz::four`. Its lookup cost also recurs in other proofs split across symbolic pieces.

## Before replay

* `crdt::mc` stopped at a stuck binding in both attempts, with zero replay processes. [PR 868](https://github.com/vrai-lang/vrai/pull/868) separately reports compiler recursion and then a 600 CPU s stop at Step192 for an automatic proposal.
* The writer hit memory for `majority::three_values` (8,338 MB). `span_tree_test::four_nodes` peaked at 8,396 MB during discovery but reported a CPU timeout. Both finished projected on the finite route.
* Writer CPU stops occurred for `aba_asyn_byz::four`, `allocator_implementation::three_clients`, `bcast_byz::{four,no_bcast}`, `elevator::{liveness_large,safety_large,safety_medium}`, `ewd998::{five,six}`, `game_of_life::four_by_four` and `key_value_store::{medium,small}`. [PR 939](https://github.com/vrai-lang/vrai/pull/939) investigates writer cost.
* The 120 CPU s discovery limit stopped `acp_sb::valid`, `bcast_folklore::four`, `boulanger::three_procs`, `btree::mc`, `chameneos::four`, `dijkstra_mutex::four`, `dining_philosophers::{anim,five}`, `dining_philosophers_pcal::five`, `echo::three_nodes`, `elevator::{safety_large,safety_medium}`, `ewd998::five`, `flash_with_mutex::{live,mc}`, `german_cmp_with_mutex::two_nodes`, `german_control::two_nodes`, `paxos::one_acceptor`, `paxos_commit::two_rms`, `pcon_proof::mc`, `pcr_product::five`, `slush::{medium,small}`, `span_tree::five_nodes`, `span_tree_test::four_nodes`, `tcp::two_peers`, `two_phase_btm::three_rms`, `vote_proof::three_acceptors`, `voting::{three_acceptors,three_ballots}` and `write_through_cache::two_procs`.
* Discovery also exhausted the clause allowance on `acp_nb::two_participants` and a split's share on `paxos::{three_acceptors,three_ballots}`.

These categories overlap. A refusal to start finite replay above the state cap is separate from exhausting a resource during replay.

## Checking the same input

The corpus stores costs, so these kernel profiles use certificates regenerated from the sources at `8a570117f`. The branch was then updated to `fbe7c9914` with the reader and search integrations. A later writer may cut a different proof. These figures use Lean 4.37.0, the CLI's normal per-process CPU limit and the hosted 8,000 MB cap. Each comparison uses the same JSON on one Linux host, one observation per piece. No proof receipts were reused.

* The CLI hit compiler recursion in `Subject.lean` before the first step on both `game_of_life::four_by_four` (2,048 step pieces and 2,048 own-state pieces) and `crdt::mc` (465 step pieces). Only kernel reduction needs the value. As in `V11Slice`, submit a safe definition with the complete elaborated body to `Lean.addDecl`. This avoids executable code generation. There is no new axiom, alternate evaluator or change to the checked equation.
* With the certificates loaded, the kernel still hit the memory cap on Game of Life's middle step piece, group 32, parts [0, 1). A loader success alone earns no coverage.
* `bcast_byz::four` had 677 groups and 18,233 step pieces, plus 2,231 own-state pieces. Every piece walked the list to fetch even the groups it skipped. In one profile, replaying just the top with an empty range took 9.95 CPU s versus 11.30 for a middle piece. The checker now looks up only the selected holes. It checks every other index against the shared length. The Lean proof `fill_eq` recovers the old lookup equation for every input, including a hole past the end. The joins and soundness proof use that equation.
* Of 1,055,179 coefficients in the arithmetic witnesses of the CRDT step, 945,248 were zero and 109,931 were one. `weigh` still consumes a fact for each coefficient. It skips addition for zero and adds the fact directly for one. Larger weights keep their full multiplication. `weigh_le` proves the same bound, which `farkas` uses to reject impossible branches.

### Kernel measurements

Both sides use the new loader to isolate checker cost. For the broadcast step, indices are zero-based positions in the flattened list of ranges. MB are process peaks.

| Piece | CPU s before | CPU s after | MB before | MB after |
|---|---:|---:|---:|---:|
| `bcast_byz::four` 0 | 12.11 | 2.56 | 2,920 | 1,140 |
| 4,558 | 12.94 | 3.10 | 3,085 | 1,265 |
| 9,116 | 12.81 | 3.22 | 3,081 | 1,262 |
| 18,232 | 11.52 | 1.41 | 2,725 | 959 |
| `crdt::mc` 232 | 2.21 | 2.04 | 1,021 | 1,012 |
| `crdt::mc` entire group 22, parts [0, 20) | 35.72 | 32.07 | 5,683 | 5,567 |

The four broadcast pieces took 49.38 → 10.29 CPU s together (79% less), with peak memory 3,085 → 1,265 MB. For the CRDT group, changing just hole lookup took 37.50 CPU s. Skipping the redundant arithmetic reduced that to 32.07. A whole group here is a timing probe that checks one contiguous range with the same kernel equation. The individual timings do not establish a full run.

### A complete projected proof

For a separate paired check I generated the `crdt::mc` certificate from the source's declared invariants once, then replayed exactly those bytes under the base and patched CLI libraries on one Linux host. Each run started with a clean job directory and ran the audit. Both returned the same projected statement, request digest, omissions and constraint. The certificate SHA-256 was `c828aed94b45ed3e4bf660aa5f6617ff9b314808d185dc8c261bb9f14ef5db68`.

| Build | Replay processes | Replay CPU s | Replay peak MB | Audit CPU s |
|---|---:|---:|---:|---:|
| Base | 261 | 338.65 | 1,196 | 0.77 |
| Patched | 261 | 294.17 | 1,107 | 0.69 |

This saves 44.48 CPU s on the same proof. It excludes the separate, unsuccessful automatic proposal that precedes it in the CLI.

## Source runs under the hosted cap

These CLI runs used separate Linux hosts with fresh homes and the hosted Lean wrapper. The base comparison uses `fbe7c9914`. The comparison below concerns status and progress because the hosts differ in speed. Proposal time includes discovery in the corpus fields. The 600 CPU s proposal budget charges writing and replay, excluding discovery. The declared-invariant attempt has its own existing 1,800 CPU s budget.

* `crdt::mc` went from one replay process on the automatic proposal to 394, then stopped at 602.53 charged CPU s. Passing the old failure costs more here (25.10 charged CPU s before). The driver's fallback to declared invariants produced an audited `verified-projected` result (2.88 proposal, 241.91 replay, 0.66 audit CPU s, 261 replay processes). The proof keeps the source constraint and omits properties and fairness. The base produced the identical projected receipt. Both ordinary comparisons failed with `a symbolic proof that no ledger has`. The ledger has no safe or violation result to compare against. The projection earns no automatic proof credit.
* `game_of_life::four_by_four` got through the loader on both routes. Each went from one to seven replay processes and stopped for memory (8,002 MB proposed, 8,003 MB declared). Its result is still unverified.
* `inner_serial::mc` stopped during discovery at 120 CPU s, then both finite attempts hit memory (28 and 23 replay processes, 411.53 and 431.54 replay CPU s, 8,003 and 8,002 MB). An isolated probe without the engine also timed out at 120 CPU s in `Propose`, before replay.
* `find_highest::mc` verified full constrained via both the proposal and slotsC (19.43 and 17.96 replay CPU s). `random_access_file::small` still lost the proposal (Part2), then verified full via slots (57.21 replay CPU s). The ordinary comparisons agreed. Both already had these final verdicts in the corpus.

## Verification

The CLI exercise `step_data` constructs a wide certificate with 65,536 holes. With the original declaration this stopped at maximum recursion depth in `Subject.lean`. With the new one the module loads and the kernel rejects the out-of-range reference in a step theorem. The symbolic controls also check wrong references in pieces outside the selected range at both levels, and a sparse combination of facts whose contradiction disappears when the middle weight changes.

The CLI's `exercise-some` recipe passed `step_data`, `symbolic_boundary` and `symbolic_steps`. The last two include missing pieces, exchanged model inputs and a proof missing its step obligations. The symbolic `controls` recipe passed 382 cases. The `review_v11` index recipe matched the 16 unsigned statements. The CLI's `judge-test` and `hosted-test` recipes passed 90 and 5 tests respectively. The coverage guard's unit tests passed 18 cases. I did not run the full corpus or the dynamic guard.

## Other measurements

* On a separate finite probe of `bcast_byz::no_bcast`, the compiler built the table of 45 states and its first slice of slots. The kernel ran out of memory in `Bound` after 36.96 CPU s (8,003 MB). This checks the read of the source, including the initializer. The initializer chooses among 1,024 subsets and 1,024 maps before filtering. Changing the state slices would leave that obligation intact.
* Compared with the older fixed input above, the newer writer trims trailing zeros, leaving 602,607 zero coefficients in 712,538 positions for `crdt::mc`. I also measured a different way to divide this proof. Joining each group's adjacent ranges before replay reduced 465 step checks to 33, but the attempt reached 615 CPU s (12.16 proposal and 602.84 replay) with a 6,466 MB peak and stopped before the final join. In another trial on macOS, keeping the separate theorems and compiling 12 per module peaked at 991 MB. The driver stopped at the same limit, with 692.32 replay CPU s including already running jobs. Neither scheduling experiment is included.
