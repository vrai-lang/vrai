# Spec and refinement correction for #606

[Run 50726205396](https://github.com/vrai-lang/vrai/actions/runs/50726205396)
replaces [run 50717564574](https://github.com/vrai-lang/vrai/actions/runs/50717564574)
for the published blocker counts. Both runs used the same 294 current
and 264 historical identities. The old producer looked only at `Set`
entries. The [corrected producer](https://github.com/vrai-lang/vrai/blob/c0281b60f2d649c10cdde29a34c16084d08becf1/ci/experimental/b0-compare/census.py#L191-L195)
also reads the inventory's separate [Spec and Refines entries](../../baseline/inventory.py#L134-L138).

## Exact comparison

| Measure | Current before | Current after | Historical before | Historical after |
| --- | ---: | ---: | ---: | ---: |
| `setting-spec` | 0 | 48 | 0 | 48 |
| `setting-refinement` | 0 | 33 | 0 | 33 |
| Both settings | 0 | 11 | 0 | 11 |
| Distinct nonempty blocker sets | 225 | 226 | 199 | 200 |
| Exact B0 matches | 0 | 0 | 0 | 0 |
| Estimated B1 language surface | 27 | 27 | 13 | 13 |

The previous zeros for the two settings were incorrect. In each snapshot,
37 identities gained only `setting-spec`, 22 gained only
`setting-refinement` and 11 gained both. All 48 other blocker counts
are unchanged. No blocker was removed. The remaining 224 current and
194 historical rows are identical.

Matching the [previous inventory](frozen/50717564574/inventory.json)
to the [new inventory](frozen/50726205396/inventory.json) by snapshot,
entry and model found no other row differences. All source revisions,
source digests, 558 exact decisions and all seven opportunity flags per
identity agree. The 27 and 13 B1 candidate lists are identical, including
their blocker sets. These are upper bounds on language coverage.
The [16 diagnostic IR decisions](b1-opportunities.md#measured-rust-ir-for-the-16-capture-exclusions)
remain separate from the hosted strict attempts. The census issued no certificates.

## Hosted evidence

Attempt 1 ran on GitHub-hosted Ubuntu 24.04. Each shard passed 13
consumer controls and 12 producer controls before publishing its artifact.
Each processed 98 current and 88 historical identities. The
[aggregate](https://github.com/vrai-lang/vrai/actions/runs/50726205396/job/156529628296)
and [log scan](https://github.com/vrai-lang/vrai/actions/runs/50726205396/job/156529742224)
also passed.

| Slot | Job | Artifact ID | Shard inventory SHA-256 |
| ---: | --- | ---: | --- |
| 0 | [156529499109](https://github.com/vrai-lang/vrai/actions/runs/50726205396/job/156529499109) | 17406029675 | `51e42ff84a1dd4e773284a40ea319317cc4f4aa445c3e2df0c858705a1b7195a` |
| 1 | [156529499157](https://github.com/vrai-lang/vrai/actions/runs/50726205396/job/156529499157) | 17406138950 | `40d7b8e01fcb9ecfc2803fc5918fdbe82359dd974e1d697f57fe82f0f5795bd1` |
| 2 | [156529498898](https://github.com/vrai-lang/vrai/actions/runs/50726205396/job/156529498898) | 17406975004 | `d7157e9d0d6dca95b2994a27515f5637f56fa30e79a3a6a0c6b5a4838501f3df` |

The [receipts](frozen/50726205396/receipts.json) bind these inventories
to run 50726205396, attempt 1, the [plan](frozen/50726205396/plan.json)
and the slot. All three downloaded shards matched their receipts and
the assigned rows of the aggregate byte for byte. Slot assignments
are unchanged. The plan digest changed because its header binds the
consumer revision and classifier digest.

| Input or artifact | Previous | Regenerated |
| --- | --- | --- |
| Consumer | [6d9f09a5d](https://github.com/vrai-lang/vrai/commit/6d9f09a5de496ab534b6827de715fce209126100) | [438ebb10e](https://github.com/vrai-lang/vrai/commit/438ebb10e873ea0bb937335da2757ee38c263cf4) |
| Producer | [93cf49506](https://github.com/vrai-lang/vrai/commit/93cf495066d3af0b5e9092e8f546f1eb1232b4c0) | [c0281b60f](https://github.com/vrai-lang/vrai/commit/c0281b60f2d649c10cdde29a34c16084d08becf1) |
| All producer files | [20 digests](frozen/50717564574/classifier.json) | [20 digests](frozen/50726205396/classifier.json) |
| Aggregate checksums | [Previous](frozen/50717564574/SHA256SUMS) | [Regenerated](frozen/50726205396/SHA256SUMS) |

The classifier manifest SHA-256 changed from
`7483007bb673fdbe173cb3e4dfc1e531ff540c825e59e650b52f2bebf43724ea`
to `165ceac916bdddfd3214adf9505b49eea158b4fe8950b53279258afecde24036`.
Nine of the 20 producer files changed. The frozen eligibility and fairness
inputs are unchanged. The [new directory](frozen/50726205396/) contains
all seven files from [aggregate artifact 17406231911](https://github.com/vrai-lang/vrai/actions/runs/50726205396/artifacts/17406231911).
Both earlier directories retain their original bytes. The [published report](report.md)
adds context and marks historical strict-admission fairness unavailable.

## Identity changes

Each row applies to both snapshots. The columns name the models
receiving each addition. A model in the last column receives both
blockers and appears only there. Each file path is relative to `spock/`.

| Entry | Spec only | Refines only | Both |
| --- | --- | --- | --- |
| `examples/effects/token_ring.spock` | – | `live` | – |
| `specs/ab_correctness.spock` | `two_data` | – | – |
| `specs/acp_nb.spock` | `two_participants`, `all_commit`, `all_abort`, `decision_reached_no_fault`, `abort_implies_no_vote`, `stronger_ac3_1` | – | – |
| `specs/acp_sb.spock` | `three_participants`, `valid`, `decision_reached_no_fault`, `abort_implies_no_vote`, `ac5` | – | – |
| `specs/allocator_implementation.spock` | – | `three_clients` | – |
| `specs/alternating_bit.spock` | – | `two_data` | – |
| `specs/async_termination_detection.spock` | `four` | – | – |
| `specs/barrier.spock` | `six` | – | – |
| `specs/barriers.spock` | – | `six` | – |
| `specs/braf.spock` | – | `braf` | – |
| `specs/consensus.spock` | `three_values` | – | – |
| `specs/ewd840.spock` | – | `ring_of_3` | – |
| `specs/ewd998.spock` | `small` | – | `small_live`, `four`, `five`, `six` |
| `specs/ewd998_chan.spock` | – | `three` | – |
| `specs/ewd998_pcal.spock` | – | `three` | – |
| `specs/german_cmp_with_mutex.spock` | `two_nodes` | – | – |
| `specs/german_control.spock` | – | – | `two_nodes` |
| `specs/german_data.spock` | – | `two_nodes` | – |
| `specs/increment_abstract.spock` | `two_threads` | – | – |
| `specs/increment_locked.spock` | – | `two_threads` | – |
| `specs/increment_racy.spock` | – | – | `two_threads` |
| `specs/increment_seq.spock` | – | `seq_threads` | – |
| `specs/internal_memory.spock` | `two_procs`, `live` | – | – |
| `specs/lock.spock` | `two_procs` | – | – |
| `specs/lock_hs.spock` | – | `two_procs` | – |
| `specs/mc_reachability.spock` | `graph_7` | – | – |
| `specs/par_reach.spock` | – | `mc` | – |
| `specs/paxos.spock` | – | `one_acceptor`, `three_acceptors`, `three_ballots` | – |
| `specs/pcr_clean.spock` | `five` | – | – |
| `specs/pcr_product.spock` | – | `five` | – |
| `specs/pcr_stages.spock` | – | – | `five` |
| `specs/peterson.spock` | – | – | `two_procs` |
| `specs/random_access_file.spock` | `small` | – | – |
| `specs/reachable.spock` | `mc` | – | – |
| `specs/replicated_log.spock` | `mc`, `exec_fair`, `stuttering`, `insufficiently_fair_a`, `insufficiently_fair_b`, `insufficiently_fair_c`, `effectively_false_a`, `effectively_false_b` | – | – |
| `specs/scheduling_allocator.spock` | `three_clients` | – | `refinement` |
| `specs/simple_allocator.spock` | `three_clients` | – | – |
| `specs/sync_termination_detection.spock` | `seven` | – | – |
| `specs/tlcmc.spock` | – | `graph_7` | – |
| `specs/vote_proof.spock` | – | `three_acceptors` | – |
| `specs/voting.spock` | – | – | `three_acceptors`, `three_ballots` |
| `specs/voucher_life_cycle.spock` | `three_vouchers` | – | – |
| `specs/voucher_transaction.spock` | – | `issue` | – |
| `specs/write_through_cache.spock` | – | `two_procs`, `live` | – |
