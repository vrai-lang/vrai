# What would proofs for every size need beyond numbers and worker counts?

Census of 25 December 2026. The source set has 166 Spock files under `spock/examples` and `spock/specs` at `e693d3723`, with 294 selected models in 165 files. The unit is a file and model name. See [F0030](../F0030-proof-direction.md).

## Answer

**194 of the 294 models are candidates for varying a parameter. Numbers and an unknown set of workers leave 28 with no other rule tagged.** The next two rules in the greedy order establish progress and freedom from deadlock. Together they bring it to 54. After that no single rule dominates: 94 of the 194 need three or more rules at once.

| Group | Models | Files |
|---|---:|---:|
| Has a size, no observed or expected failure | 194 | 127 |
| Refuted at the listed size or written to expect failure | 66 | 47 |
| No size to vary (two-process locks, an 8-bit wrap, one job) | 27 | 21 |
| Checks assumptions only, no behaviour | 7 | 6 |

A file can appear in more than one group. Rule counts below use the 194 candidates.

These are estimates of the operations a proof would need. A model may require a stronger invariant, hit a checked arithmetic fault, or fail at another size. The count includes literal-bound examples and even `ddmin_unbounded`, which the measured reader could not load. It is not an admission or success count.

**Baseline assumed here:** symbolic numbers with linear arithmetic, comparing worker numbers, an unknown finite set of workers, maps and sets indexed by them, and "for all workers" or "some worker" one level deep. The measured [f0 routes](2026-12-25-language-gaps.md) fix the values for a request. Record and message layouts stay fixed even when a set of records grows.

## What each rule could unblock

"Needs it" counts every model that uses the construct. "Only this missing" counts models that would become expressible by adding that rule alone.

| Rule | Needs it: models (files) | Only this missing: models (files) | Example |
|---|---:|---:|---|
| **Some worker can always move** (no deadlock, for any number) | 95 (64) | 9 (8) | `barrier`, `two_phase_btm` |
| **Work finishes** (liveness, with a measure that grows with the size) | 69 (49) | 12 (4) | `coffee_can`, `acp_nb` |
| **Sequences** (queues, logs, input lists) | 52 (35) | 2 (2) | `fifo` |
| **Choose, least or greatest element** | 49 (28) | 0 | `disruptor_spmc` |
| **Cardinality** (how many workers are in a set) | 42 (31) | 2 (1) | `barriers`, `consensus` |
| **Sets of messages or records** | 37 (24) | 3 (1) | `two_phase` |
| **Refinement** (the map holds at every size) | 30 (23) | 1 (1) | `german_control` |
| **Recursive functions** | 27 (23) | 0 | `pcon_proof` |
| **Quantifier alternation** (for all, there exists) | 22 (11) | 0 | `voting` |
| **Multiplying or dividing by a size** | 18 (8) | 4 (1) | `ddmin` |
| **Two quorums share a member** | 16 (12) | 0 | `paxos` |
| **Sum over all workers** | 13 (6) | 2 (2) | `ewd998`, `chameneos` |
| **Graphs** (paths, trees, reachability) | 13 (12) | 1 (1) | `echo` |
| **Rings** (the neighbour after the last is the first) | 11 (7) | 0 | `token_ring` |
| **Past or deadline** | 3 (2) | 2 (1) | `history_idioms` |
| **Branching** | 1 (1) | 0 | `snapshot_order` |
| **Probability** | 0 | 0 | all five such models have no size |
| **Recursive types** | 0 | 0 | none reached by any model |

Quorums, choice, recursion and alternation each need at least one other rule to complete a tag set. For example, the voting models combine quorums, alternation and message sets.

If the baseline already includes "some worker can always move", 37 models need nothing more. The single-rule gains then become: work finishes 17, message sets 5, sequences 5, refinement 4, multiplying by a size 4, cardinality 3, rings 3.

## Cumulative estimates

Each row adds one rule to all those above it. Each step chooses the rule that completes the most tag sets.

| Add | Models | Files |
|---|---:|---:|
| numbers and workers | 28 | 25 |
| work finishes | 40 | 28 |
| some worker can always move | 54 | 40 |
| cardinality | 63 | 46 |
| choose, least, greatest | 73 | 51 |
| sequences | 89 | 59 |
| refinement | 100 | 69 |
| message sets | 110 | 75 |
| recursive functions | 121 | 84 |
| multiplying or dividing by a size | 132 | 89 |
| quantifier alternation | 143 | 92 |
| quorums | 158 | 103 |
| graphs | 171 | 115 |
| sums | 180 | 120 |
| rings | 191 | 127 |
| past, then branching | 194 | 127 |

**Safety alone.** 155 of the 194 models claim an invariant, a step property or an "always". Counting only those claims and dropping liveness, deadlock, refinement, past, branching and probability tags, 43 models in 34 files need nothing beyond numbers and workers. Cardinality brings that to 53, choose to 60 and sequences to 73.

This order maximizes immediate tag coverage. The [proposed implementation order](../F0030-proof-direction.md) also weighs proof dependencies and reuse.

## What could grow

| Kind | Models | Files |
|---|---:|---:|
| Interchangeable participants | 113 | 74 |
| A number (bound, capacity, length) | 103 | 66 |
| Growing collections (queues, messages, histories) | 75 | 49 |
| Data values | 49 | 31 |
| Participants whose number or neighbour matters | 23 | 14 |
| Quorums or thresholds | 20 | 15 |
| A graph | 15 | 14 |

These overlap. In 86 models only a number or the participants grow.

175 of the 194 have an atom domain or a non-Boolean model constant detectable by the classifier. Check whether it actually controls the proposed size. The remaining 19 are tagged literal. Check the source by hand before generalizing them, especially entries absent from the dump. Replacing a literal domain changes the program. 81 models have assumptions that would become conditions of the theorem (such as N > 3T). 32 have a constraint setting. A constrained claim retains the boundary checks described in F0030.

## What they claim

| Claim | All 294 | The 194 |
|---|---:|---:|
| Safety (invariant) | 194 | 144 |
| No deadlock (on by default) | 168 | 119 |
| Liveness | 74 | 69 |
| Step property | 38 | 27 |
| Refinement | 33 | 30 |
| "Always" as a temporal property | 17 | 16 |
| Past or deadline | 15 | 3 |
| Branching | 11 | 1 |
| Probability | 5 | 0 |
| Types and bounds only | 8 | 6 |

The past, branching and probability models are nearly all small teaching examples without a size, or claims meant to fail. Their small marginal effect here says little about the need for language support.

## Method and judgment

The syntax inventory supplied reachable functions, constants, collections, operators, quantifier nesting and settings. The categories below also use human judgments about what could grow and which operations matter. Corrections to the inferred rule sets affected 73 models in 51 files. Seven entries were classified from source outside the dump, the two models each in `escrow_ghost`, `generic_pipeline` and `order_pipeline`, plus `ddmin_unbounded`. Claim tags describe inferred duties. Written settings, including empty or inherited ones, can give different counts.

The [hosted baseline](https://github.com/vrai-lang/vrai/actions/runs/51806873653) refuted 58. Another eight declare an expected failure without a checked refutation in that run. An expectation is test metadata. Only an actual counterexample within the proposed domain rules out a claim over the entire domain. Both groups are excluded from the opportunity estimates.

## Limits

- This reads syntax. A rule marked as needed might be avoidable with a cleverer invariant, and an invariant still to be found might need a rule not marked. Alternation is the likeliest to be undercounted, since only claims as written were examined.
- "No deadlock" is marked wherever participants or a graph vary. In some models one action is always possible and the proof would be easy.
- "Choose" includes picking any default value (`internal_memory`, `flash_with_mutex`), which is easier than a least element. "Recursive functions" includes helpers that only list all inputs or orders (`find_highest`, `majority`, `scheduling_allocator`).
- The candidates include unverified requests. Some may fail at another size.
- Variants of one file count separately. `ddmin` and `replicated_log` have 8 each, so compare the file counts too.

## How to check the totals

Expand the grouped rows below once per model. Exclude rows marked refuted, expected failure, no size or assumptions. For each candidate take its set of rule tags. At each step count all sets contained in the rules added so far, then count distinct files among those rows. “Nothing” means an empty tag set. The 175/19 split and the assumption and constraint counts come from the source inventory, independently of these tags.

## Every model

Models of a file with the same answers share a row. Rule names: live = work finishes, stuck = some worker can always move, count = cardinality, msgs = message sets, seqs = sequences, rec = recursive functions, alt = quantifier alternation, arith = multiplying or dividing by a size, prob = probability. For refutations, expected failures and models without a size the last column is for information only and is not in the counts.

| File | Models | Could grow | Kinds | Claims | Needs beyond numbers and worker counts |
|---|---|---|---|---|---|
| ab_correctness | two_data | values sent | data | no deadlock | nothing |
| aba_asyn_byz | four | processes, faults, thresholds | number, participants, quorums | safety, no deadlock, always, liveness with fairness | live, stuck, count |
| acp_nb | two_participants | participants | participants | safety, step, liveness with fairness | live |
| acp_nb | all_commit, all_abort, decision_reached_no_fault | participants | participants | liveness with fairness | live |
| acp_nb | refuted: abort_implies_no_vote, stronger_ac3_1 | participants | participants | safety | nothing |
| acp_nb_wrong | refuted: two_participants | participants | participants | safety | nothing |
| acp_sb | three_participants | participants | participants | types only | nothing |
| acp_sb | valid | participants | participants | safety, liveness with fairness | live |
| acp_sb | decision_reached_no_fault, ac5 | participants | participants | liveness with fairness | live |
| acp_sb | refuted: abort_implies_no_vote | participants | participants | safety | nothing |
| allocator_implementation | three_clients | clients, resources, messages, schedule | participants, collections | safety, no deadlock, refinement | stuck, count, msgs, seqs, refine, rec |
| alternating_bit | two_data | queue lengths, values | number, collections, data | no deadlock, refinement, liveness with fairness | live, seqs, refine |
| async_termination_detection | four | nodes, pending messages | number, participants | safety, no deadlock, always, liveness with fairness | live, stuck |
| asynch_interface | three_data | values sent | data | no deadlock | nothing |
| bakery | two_procs | processes, tickets | number, ordered participants | safety | nothing |
| barrier | six | processes | participants | no deadlock, step | stuck |
| barriers | six | processes | participants | safety, no deadlock, refinement | stuck, count, refine |
| bcast_byz | four | processes, faults, thresholds | number, participants, quorums | safety, no deadlock, always, liveness with fairness | live, stuck, count |
| bcast_byz | no_bcast | processes, faults, thresholds | number, participants, quorums | safety, no deadlock, liveness | live, stuck, count |
| bcast_folklore | four | processes, crashes | number, participants | safety, no deadlock, always, liveness with fairness | live, stuck |
| binary_search | five_values | length of the input, values | number, collections, data | safety, no deadlock, liveness with fairness | live, seqs, rec |
| bosco | four | processes, faults, thresholds, echoes | number, participants, quorums, collections | safety, no deadlock | stuck, count, msgs, quorum |
| boulanger | three_procs | processes, tickets | number, ordered participants | safety, no deadlock | stuck |
| braf | braf | file length, buffer size, symbols | number, collections, data | safety, no deadlock, step, refinement | seqs, refine, rec, alt, arith |
| btree | mc | keys, nodes, occupancy, tree shape | number, collections, graph, data | safety, no deadlock | stuck, count, seqs, choose, rec, graph |
| car_talk_puzzle | assumptions: model_1 | weight, pieces | number | assumptions only | rec, arith |
| car_talk_puzzle | assumptions: model_2 | weight, pieces | number | assumptions only | choose, rec |
| cat | odd_boxes, even_boxes | boxes | number | no deadlock, liveness with fairness | live |
| cf1s_folklore | four_procs | processes, faults, thresholds | number, participants, quorums | no deadlock, always, liveness with fairness | live, stuck, count |
| chameneos | four | creatures, meetings | number, participants | safety | sum |
| chang_roberts | three | ring length | ordered participants, collections | safety, liveness with fairness | live, ring |
| channel | three_data | values sent | data | no deadlock | nothing |
| checkpoint_coordination | three | nodes, log length, majority | number, participants, quorums, collections | safety, no deadlock | stuck, count, choose, quorum |
| checkpoint_coordination | refuted: failure | nodes, log length, majority | number, participants, quorums, collections | safety, no deadlock | stuck, count, choose, quorum |
| cigarette_smokers | three_ingredients | ingredients | participants | safety, no deadlock | stuck, count, choose |
| coffee_can | hundred_beans, thousand_beans, three_thousand_beans | beans | number | no deadlock, step, liveness with fairness | live |
| consensus | inductive, three_values | values | data | safety | count |
| consensus | live | values | data | safety, liveness with fairness | live, count |
| crdt | mc | nodes, counts | number, participants | safety, no deadlock, liveness with fairness | live, stuck, choose |
| ddmin | ddmin_monotone, ddmin_stateful, ddmin_dual_minimal, ddmin_tight_budget | length of the input, attempts | number, collections | safety, step, always | seqs, alt, arith |
| ddmin | ddmin_protocol, ddmin_protocol_tight, ddmin_protocol_singleton | length of the input, budget | number | safety, step | arith |
| ddmin | ddmin_unbounded | length of the input, budget (already left open) | number | safety, step | arith |
| die_hard | refuted: die_hard | jug sizes | number | safety, no deadlock | nothing |
| die_harder | refuted: three_and_five | jugs, sizes | number, participants | safety, no deadlock | stuck |
| die_hardest | refuted: five_three_three | jugs, sizes | number, participants | safety, no deadlock | stuck, choose, arith |
| dijkstra_mutex | three | processes | participants | safety, no deadlock, liveness with fairness | live, stuck |
| dijkstra_mutex | four | processes | participants | safety, no deadlock | stuck |
| dining_philosophers | five | philosophers round a table | ordered participants | safety, no deadlock, liveness with fairness | live, stuck, count, ring |
| dining_philosophers | anim | philosophers round a table | ordered participants | no deadlock | stuck, ring |
| dining_philosophers_pcal | five | philosophers round a table | ordered participants | safety, no deadlock, liveness with fairness | live, stuck, ring |
| disruptor_mpmc | mpmc | writers, readers, buffer size | number, participants, collections | safety | count, seqs, choose, arith |
| disruptor_mpmc | mpmc_liveliness | writers, readers, buffer size | number, participants, collections | safety, liveness with fairness | live, count, seqs, choose, arith |
| disruptor_spmc | spmc | readers, buffer size | number, participants, collections | safety, liveness with fairness | live, count, seqs, choose, arith |
| echo | three_nodes | nodes, the graph, messages | participants, graph, collections | safety, no deadlock | stuck, count, msgs, choose, rec, graph |
| elevator | safety_small, safety_medium, safety_large | people, elevators, floors | number, participants | safety, no deadlock | stuck, msgs, choose, alt |
| elevator | liveness_medium, liveness_large | people, elevators, floors | number, participants | safety, no deadlock, liveness with fairness | live, stuck, msgs, choose, alt |
| escrow_ghost | conserved_escrow | amounts and the deposit cap | number | safety, no deadlock | nothing |
| escrow_ghost | expected failure: leaked_fee | amounts and the deposit cap | number | safety, no deadlock | nothing |
| ewd687a | mc | processes, the graph, message counts | number, participants, graph | safety, liveness with fairness | live, count, rec, alt, graph |
| ewd840 | ring_of_3 | ring length | ordered participants | safety, refinement, liveness with fairness | live, refine |
| ewd840 | json | ring length | ordered participants | safety | nothing |
| ewd998 | small | ring length, message counts | number, ordered participants | safety | sum |
| ewd998 | small_live, four, five, six | ring length, message counts | number, ordered participants | safety, refinement, liveness with fairness | live, refine, sum |
| ewd998_chan | three | ring length, messages | ordered participants, collections | safety, refinement | count, seqs, choose, refine |
| ewd998_chan | no size: trace | nothing: one recorded log | none | types only | seqs |
| ewd998_pcal | three | ring length, messages | ordered participants, collections | no deadlock, refinement | stuck, msgs, choose, refine |
| fair_recovery | no size: plant | nothing: one job | none | types only | nothing |
| fair_recovery | no size: ordinary | nothing: one job | none | branching | branch |
| fair_recovery | no size: fair | nothing: one job | none | past or deadline, branching | past, branch |
| fair_recovery | expected failure: unfair_parking | one job | none | branching | branch |
| fast_paxos | four_replicas | replicas, ballots, quorums, messages, values | number, participants, quorums, collections, data | safety, no deadlock, step | stuck, count, msgs, quorum |
| fee_split_rational | exact_split | amounts, number of deposits | number | types only | nothing |
| fee_split_rational | refuted: rounding_dust | amounts, number of deposits | number | safety | nothing |
| fifo | three_messages | queue length, values | number, collections, data | no deadlock | seqs |
| find_highest | mc | length of the input, values | number, collections, data | safety, no deadlock | seqs, rec |
| flash_with_mutex | mc | nodes, data | participants, data | safety, no deadlock | stuck, choose |
| flash_with_mutex | live | nodes, data | participants, data | no deadlock, liveness with fairness | live, stuck, choose |
| fp_drift_vs_rational | no size: exact_rational_sum | nothing: ten additions of 0.1 are the point | none | safety | arith |
| fp_drift_vs_rational | refuted: f32_accumulation_drift, f16_overflow_nan | ten additions of 0.1 are the point | none | safety | arith |
| fx/init_order | m | nodes, each with its own counter | participants | types only | nothing |
| fx/keyed_log | mem, tail | nodes and their logs | participants, collections | no deadlock | stuck, seqs |
| fx/token_ring | bag, fifo, lossy | ring length, messages in the network | ordered participants, collections | safety, no deadlock | stuck, ring, sum |
| fx/token_ring | live | ring length, messages in the network | ordered participants, collections | safety, no deadlock, refinement | stuck, refine, ring, sum |
| fx/two_counters | m | nodes, each with its own counter | participants | types only | nothing |
| game_of_life | four_by_four | side of the grid | graph | no deadlock | stuck |
| generic_pipeline | calibrated_batch | length of the batch, gain | number, collections | safety | seqs, sum, arith |
| generic_pipeline | refuted: unclipped_gain | length of the batch, gain | number, collections | safety | seqs, sum, arith |
| german_cmp_with_mutex | two_nodes | caches | participants | safety, no deadlock | stuck |
| german_control | two_nodes | caches | participants | safety, no deadlock, refinement | stuck, refine |
| german_data | two_nodes | caches, data | participants, data | safety, no deadlock, refinement | stuck, refine |
| hanoi | refuted: five_disks, three_disks | disks, towers | number | safety, no deadlock | count, choose |
| history_ghost_map | clean | items | participants | step | nothing |
| history_ghost_map | refuted: stale | items | participants | step | nothing |
| history_idioms | clean | revisions | number | safety, step | nothing |
| history_idioms | clean_native, unhold_ship_native | revisions | number | past or deadline | past |
| history_idioms | refuted: naive_prev_distinct, skip_ghost, revise_ready_ghost, ship_held_ghost | revisions | number | safety | nothing |
| history_idioms | refuted: skip_native, revise_ready_native, ship_held_native | revisions | number | past or deadline | past |
| history_idioms | refuted: skip_step, ship_held_step | revisions | number | step | nothing |
| history_idioms | revise_ready_step, unhold_ship_step | revisions | number | step | nothing |
| history_idioms | unhold_ship_ghost | revisions | number | safety | nothing |
| history_read_index | flat | read contexts, messages, queue | number, collections | types only | msgs, seqs |
| hour_clock | no size: hc | nothing: twelve hours | none | no deadlock | nothing |
| hour_clock | no size: hc2 | nothing: twelve hours | none | no deadlock, step | arith |
| hour_clock | no size: live | nothing: twelve hours | none | no deadlock, liveness with fairness | live |
| huang | five | processes, messages, splits of the weight | participants, collections | safety, always, liveness with fairness | live, seqs, rec, alt, sum, arith |
| increment_abstract | two_threads | threads | participants | types only | nothing |
| increment_locked | two_threads | threads | participants | refinement | refine |
| increment_racy | refuted: two_threads | threads | participants | refinement | refine |
| increment_seq | seq_threads | threads | participants | refinement | seqs, refine |
| inner_sequential | mc | processors, registers, addresses, queue | number, participants, collections, data | safety, no deadlock, liveness with fairness | live, stuck, count, seqs, choose |
| inner_serial | mc | processors, registers, addresses, queue, order | number, participants, collections, data | safety, no deadlock, liveness with fairness | live, stuck, count, msgs, seqs, choose, rec |
| internal_memory | two_procs | processors, addresses, values | participants, data | no deadlock | stuck, choose |
| internal_memory | live | processors, addresses, values | participants, data | no deadlock, liveness with fairness | live, stuck, choose |
| key_value_store | small, medium | transactions, keys, values | participants, data | safety, no deadlock | stuck |
| kvstore | three_keys | keys, values | participants, data | no deadlock | stuck |
| lamport_mutex | three_procs | processes, clocks, channels | number, ordered participants, collections | safety, no deadlock | stuck, seqs |
| lease_deadline | no size: two_changes | nothing: phases are the point | none | no deadlock, past or deadline | past |
| lease_deadline | refuted: one_change | phases are the point | none | no deadlock, past or deadline | past |
| least_circular_substring | small, medium | length of the string, alphabet | number, collections, data | safety, no deadlock | seqs, rec, arith |
| lock | no size: two_procs | nothing: two processes are the algorithm | none | safety, no deadlock | nothing |
| lock_hs | no size: two_procs | nothing: two processes are the algorithm | none | safety, no deadlock, refinement | refine |
| lost_update | refuted: two_procs | processes | participants | safety | count |
| lost_update | no size: one_proc | nothing: one process is the point | none | safety | count |
| majority | three_values | length of the input, values | number, collections, data | safety | count, seqs, rec |
| mc_reachability | graph_7 | the graph | graph, collections | no deadlock, liveness with fairness | live, stuck, msgs, seqs, choose, graph |
| missionaries_and_cannibals | refuted: three_each | people | participants | safety, no deadlock | stuck, count |
| multi_paxos | small, mc | replicas, ballots, log, messages, commands | number, participants, quorums, collections, data | safety, no deadlock | stuck, count, msgs, seqs, choose, rec, quorum, alt |
| museum_capacity | ticketed_entry | visitors, capacity | number, participants | safety, no deadlock | stuck, count |
| museum_capacity | refuted: open_door | visitors, capacity | number, participants | safety, no deadlock | stuck, count |
| natural_stock | two_units | stock | number | safety | nothing |
| natural_stock | refuted: lost_unit | stock | number | safety | nothing |
| nbacc_ray97 | two | processes, votes sent | participants, collections | no deadlock | stuck, msgs |
| nbacg_guer01 | three | processes | participants | safety, no deadlock, always, liveness with fairness | live, stuck, count |
| order_pipeline | validated_orders | amounts | number | safety | nothing |
| order_pipeline | refuted: unchecked_discount | amounts | number | safety | nothing |
| packet_sequence | no size: wrapped | nothing: 8-bit wrap is the point | none | safety | nothing |
| packet_sequence | refuted: no_reuse | 8-bit wrap is the point | none | safety | nothing |
| par_reach | mc | processes, the graph | participants, graph | safety, no deadlock, refinement | stuck, refine |
| paxos | one_acceptor, three_acceptors, three_ballots | acceptors, ballots, quorums, messages, values | number, participants, quorums, collections, data | safety, no deadlock, refinement | stuck, msgs, refine, quorum, alt |
| paxos_commit | two_rms | resource managers, acceptors, ballots, messages | number, participants, quorums, collections | safety, no deadlock | stuck, msgs, choose, quorum |
| pcon_proof | mc | acceptors, ballots, quorums, messages, values | number, participants, quorums, collections, data | safety, no deadlock | stuck, msgs, rec, quorum, alt |
| pcr_clean | five | molecules | number | safety, no deadlock, step | nothing |
| pcr_product | five | molecules | number | safety, refinement, liveness with fairness | live, refine |
| pcr_stages | five | molecules | number | safety, refinement, liveness with fairness | live, refine |
| peterson | no size: two_procs | nothing: two processes are the algorithm | none | safety, no deadlock, refinement | refine |
| prisoner | three, three_light_unknown, solo, solo_light_unknown | prisoners | number, participants | safety, no deadlock, liveness with fairness | live, stuck, count, choose |
| prisoners | four | prisoners | number, participants | safety, no deadlock, liveness with fairness | live, stuck, sum |
| protocol_frames | no size: bounded_telemetry | nothing: text tag and float values | none | safety, no deadlock | nothing |
| protocol_frames | refuted: unchecked_drift | text tag and float values | none | safety, no deadlock | nothing |
| queens | refuted: four | board size | number | safety | msgs, seqs, rec |
| queens_pluscal | refuted: four | board size | number | safety, no deadlock, liveness with fairness | live, msgs, seqs, rec |
| quicksort | three_values | length of the input, values | number, collections, data | safety, no deadlock, liveness with fairness | live, count, msgs, seqs, choose, rec, alt |
| quorum_rational | supermajority_intersects | nodes and the two-thirds quorum | participants, quorums | safety, no deadlock | stuck, count, quorum |
| quorum_rational | refuted: half_quorum_splits | nodes and the two-thirds quorum | participants, quorums | safety, no deadlock | stuck, count, quorum |
| random_access_file | small | file length, symbols | number, collections, data | no deadlock | seqs, rec |
| reachability_test | assumptions: all_graphs | the graph | graph | assumptions only | count, rec |
| reachable | mc | the graph | graph | safety, no deadlock, liveness with fairness | live, stuck, rec, graph |
| readers_writers | three | actors, waiting line | participants, collections | safety, no deadlock, liveness with fairness | live, stuck, count, seqs |
| real_time_hour_clock | refuted: mc | clock rates | number | no deadlock, liveness | live |
| recovery_choices | no size: recoverable | nothing: one job | none | past or deadline, branching | past, branch |
| recovery_choices | expected failure: no_rollback | one job | none | past or deadline, branching | past, branch |
| recovery_choices | expected failure: may_retry_forever | one job | none | branching | branch |
| recovery_routes | no size: every_site_recoverable, can_wait_forever | nothing: named routes | none | no deadlock, branching | branch |
| recovery_routes | expected failure: recovery_not_inevitable | named routes | none | no deadlock, branching | branch |
| replicated_log | mc, exec_fair, effectively_false_a, effectively_false_b | nodes, log, transactions | participants, collections, data | safety, no deadlock, always | stuck, seqs, choose |
| replicated_log | stuttering | nodes, log, transactions | participants, collections, data | safety, no deadlock, liveness | live, stuck, seqs, choose |
| replicated_log | insufficiently_fair_a, insufficiently_fair_b, insufficiently_fair_c | nodes, log, transactions | participants, collections, data | safety, no deadlock, liveness with fairness | live, stuck, seqs, choose |
| reset_cause | no size: one_reader | nothing: one reader is the point | none | no deadlock | seqs |
| reset_cause | no size: same_open_reader | nothing: one reader is the point | none | no deadlock, branching | seqs, branch |
| reset_cause | refuted: seek_completion, seek_withdrawal | one reader is the point | none | safety, no deadlock | seqs |
| retry_delivery | no size: fair_coin | nothing: one message | none | no deadlock, probability | prob |
| retry_delivery | expected failure: scheduler_can_refuse | one message | none | no deadlock, probability | prob |
| retrying_delivery | no size: retry | nothing: one message | none | probability | prob |
| retrying_delivery | expected failure: may_park, may_lose | one message | none | probability | prob |
| sailfish | three_nodes | nodes, rounds, quorums, the graph of blocks | number, participants, quorums, graph, collections | safety, no deadlock | stuck, msgs, seqs, choose, rec, quorum, graph |
| scheduling_allocator | three_clients | clients, resources, schedule | participants, collections | safety, no deadlock, liveness with fairness | live, stuck, seqs, rec |
| scheduling_allocator | refinement | clients, resources, schedule | participants, collections | no deadlock, refinement | stuck, seqs, refine, rec |
| seat_reservations | first_booking_wins | seats, guests | participants, data | step | nothing |
| seat_reservations | refuted: booking_overwritten | seats, guests | participants, data | step | nothing |
| sensor_trace | hidden_samples | number of samples | number | no deadlock | nothing |
| sensor_trace | refuted: stale_at_start | number of samples | number | no deadlock, always | nothing |
| sequence_window | no size: wrap_safe | nothing: 8-bit wrap is the point | none | no deadlock, step | nothing |
| sequence_window | refuted: clamped_sequence | 8-bit wrap is the point | none | no deadlock, step | nothing |
| shipping_history | no size: signed_orders | nothing: named stages | none | past or deadline | past |
| shipping_history | refuted: missing_signoff | named stages | none | past or deadline | past |
| signed_release | no size: reviewed_release | nothing: named stages | none | no deadlock, past or deadline | past |
| signed_release | refuted: unsigned_release | named stages | none | no deadlock, past or deadline | past |
| simple | five | processes in a circle | ordered participants | safety, no deadlock | stuck, ring |
| simple_allocator | three_clients | clients, resources | participants | safety, no deadlock, liveness with fairness | live, stuck |
| simple_math | assumptions: seven_values | seven named values | none | assumptions only | nothing |
| simple_regular | eight | processes in a circle | ordered participants | safety, no deadlock | stuck, ring |
| simplified_paxos | four_replicas | replicas, ballots, quorums, messages, values | number, participants, quorums, collections, data | safety, no deadlock, step | stuck, msgs, choose, quorum |
| single_lane_bridge | two_each_way | cars, road, waiting line | number, participants, collections | safety, no deadlock, liveness with fairness | live, stuck, count, seqs, choose, rec |
| sliding_puzzles | refuted: klotski | one puzzle | none | safety, no deadlock | msgs, choose |
| slush | small, medium | nodes, rounds, sample size, messages | number, participants, collections | safety, no deadlock | stuck, count, msgs, choose |
| snapshot_order | two_views | revisions | number | no deadlock, step | nothing |
| snapshot_order | both_orders_reachable | revisions | number | no deadlock, step, past or deadline, branching | past, branch |
| snapshot_order | refuted: seek_capture_first, seek_publish_first | revisions | number | safety, no deadlock, step | nothing |
| span_tree | five_nodes | nodes, the graph | participants, graph | safety, liveness with fairness | live, graph |
| span_tree_test | four_nodes | nodes, the graph | participants, graph | safety, liveness with fairness | live, graph |
| spanning | refuted: mc | processes, the graph | participants, graph | safety, no deadlock | stuck, msgs, graph |
| spock_cache_dst | spock_cache_dst | writes and faults counted | number | safety, step | nothing |
| spock_check_dst | spock_check_dst | builds and hits counted | number | safety, step | nothing |
| stale_shrink | patient, patient_waits_twice | nodes, delays, snapshots | number, participants, collections | safety, no deadlock | stuck, count, seqs, arith |
| stale_shrink | refuted: tie_break_cascade, patient_too_short | nodes, delays, snapshots | number, participants, collections | safety, no deadlock | stuck, count, seqs, arith |
| stock_ledger | conserved | stock | number | safety | nothing |
| stock_ledger | refuted: lost_unit | stock | number | safety | nothing |
| stones | assumptions: forty_pounds | weight, pieces | number | assumptions only | rec, arith |
| sums_even | assumptions: mc | the number | number | assumptions only | nothing |
| sync_termination_detection | seven | nodes | participants | safety, no deadlock, always, liveness with fairness | live, stuck |
| tcommit | three_rms | resource managers | participants | safety | nothing |
| tcp | two_peers | messages in the channels (two peers are the protocol) | collections | safety, no deadlock, liveness with fairness | live, seqs |
| tide_ferry | no size: recurring_windows | nothing: one ferry | none | no deadlock, liveness with fairness | live |
| tide_ferry | refuted: windows_missed | one ferry | none | no deadlock, liveness with fairness | live |
| tlcmc | graph_7 | the graph | graph, collections | safety, no deadlock, refinement, liveness with fairness | live, stuck, seqs, choose, refine, rec, graph |
| token_bucket_rational | bounded_bucket | capacity, rates | number | safety | nothing |
| token_bucket_rational | refuted: uncapped_burst | capacity, rates | number | safety | nothing |
| token_ring | six | ring length, counter size | number, ordered participants | liveness with fairness | live, ring |
| transitive_closure | assumptions: up_to_three | the relation | graph | assumptions only | count, choose, rec |
| two_phase | three_rms | resource managers, messages | participants, collections | safety, no deadlock | stuck, msgs |
| two_phase_btm | three_rms | resource managers | participants | safety, no deadlock | stuck |
| two_phase_handshake | no size: mc | nothing: two sides are the protocol | none | safety, no deadlock | nothing |
| vote_proof | three_acceptors | acceptors, ballots, quorums, values | number, participants, quorums, data | safety, refinement | msgs, refine, rec, quorum, alt |
| voting | three_acceptors, three_ballots | acceptors, ballots, quorums, values | number, participants, quorums, data | safety, refinement | msgs, refine, quorum, alt |
| voucher_life_cycle | three_vouchers | vouchers | participants | safety | nothing |
| voucher_transaction | issue | vouchers, holders, counterparties, messages | participants, collections | safety, refinement | msgs, refine |
| voucher_transaction | transfer, redeem, cancel | vouchers, holders, counterparties, messages | participants, collections | safety | msgs |
| wait_for_deadlock | ordered_locks | transactions, locks | participants, graph | safety | graph |
| wait_for_deadlock | refuted: unordered_locks | transactions, locks | participants, graph | safety | graph |
| write_options | two_keys | stored entries, capacity | number, collections | no deadlock | seqs |
| write_options | refuted: seek_equal, seek_changed | stored entries, capacity | number, collections | no deadlock, step | seqs |
| write_options | refuted: seek_quiet, seek_normal | stored entries, capacity | number, collections | safety, no deadlock | seqs |
| write_through_cache | two_procs | processors, addresses, values, queue | number, participants, collections, data | safety, no deadlock, refinement | stuck, seqs, choose, refine, rec |
| write_through_cache | live | processors, addresses, values, queue | number, participants, collections, data | no deadlock, refinement | stuck, seqs, choose, refine, rec |
| yo_yo | five_nodes | nodes, the graph | participants, graph | safety, no deadlock, step, liveness with fairness | live, stuck, msgs, choose, graph |
| yo_yo_pruning | five_nodes | nodes, the graph | participants, graph | safety, liveness with fairness | live, count, msgs, choose, graph |
| yo_yo_pruning | all_graphs | nodes, the graph | participants, graph | safety, liveness with fairness | live, count, msgs, choose, rec, graph |
