# Refinement maps from the CLI to the release

Experimental and unsigned. This is what Wave 12C delivers on top of the statement and certificates of
[12R](../v11/TASKS_REFINE.md): a model with `refines = [spec via map]` gets a claim that says what became of
every request.

## What a result says

| Model | Statement | `scope.omitted` | `refinements` in the result |
| --- | --- | --- | --- |
| no `refines` | as before | unchanged | absent |
| replayed, every request judged | `RefineStatementV11.Claim`, route `finite` | without `refines` | every request, none `open` |
| replayed, some request open | the same | lists it, so it needs consent | every request, those `open` also in `pending` |
| symbolic, or no verdict on a step property | as before 12C | lists it, so it needs consent | absent, all are in `pending` |

- A request is known by its occurrence, the `position` of the setting and its `index` in the list. Equal requests are two.
- `selected` means that the proof judges it. A `fair` spec and an `unsupported` one stay open, with that reason.
- A safe claim is about every raw start, every state within the constraints and every raw step out of one. So an
  excluded start or target hides nothing.
- A failure is `refinementStart` or `refinementStep` with the occurrence. It decides that request. The others stay open
  in the scope, also if they were `selected`, because a trace does not judge them.
- A state that fails, or a step property, comes first, as in the engine. Then every request stays open.
- A map or a spec that faults, or that exceeds a budget while it is replayed, gives `unverified`. Consent does not help.

## The path

1. **Rust.** `spock_types` keeps a `RefinementRequest` for each request behind `experimental-source-certificate`: the
   occurrence, and the indices of the property, the images and the steps that it generates. `hunt` drops the fair
   ones by these indices and never reads a label. `verdict` takes a `TemporalViolated` only with a `Prefix` trace. If
   Lean leaves out a request that the engine judged, the engine is asked again about the same ones. A claim that says
   nothing about the requests gets no second question, so a request that fails withholds it.
2. **Select** replays the engine's trace and proposes a closure, or a trace with the occurrence that fails. If a
   request has no answer it stops. It never proposes the older claim instead.
3. **Kernel.** [`V11RefineFast`](../v11_cert/V11RefineFast.lean) checks the requests over the table that the states
   already have, slice by slice (`mapslice`). A failure is one check, `brokenR`, on `map.json`.
4. **Release** reads the requests and their standings from the source again, restates the claim with its route, and
   requires the theorems of that route. A packet that says anything else about a request is refused.

| Evidence | Route | Theorems that the audit requires besides those for the states and steps |
| --- | --- | --- |
| closure, at most 32 states | `whole` | `opensAll`, `Refines` |
| closure, more states | `slots`, `slotsC` | `Fast.safeR`, `FastC.safeR` |
| trace to a request that fails | `map` | `brokenR_sound`, `violationR` |

## Exit gates

| Gate | Result |
| --- | --- |
| `peterson::two_procs`, `refines@3` | verified-full, 42 states by slot |
| `increment_locked::two_threads`, both maps of `refines@2` | verified-full, 9 states |
| `increment_racy::two_threads` | refuted, request `2.0` on a step, 5 states: both threads read 0 and both write 1 |
| Cap | 2,000 states with a refinement are proved and 2,001 give `limit: state count` |

## The 27 rows

These are the rows of the proof ledger at `ba7cbc8d0` with `refines` among the exclusions: 19 with outcome `safe` and 22
requests, and 8 more with 8 requests. The five other corpus models with `refines` are not in it. They are
`alternating_bit::two_data` (fair spec, open), and `ewd998_chan::three`, `tlcmc::graph_7` and both of
`write_through_cache`, which are over the cap.

| Request | Of the 22 | Of the 8 |
| --- | ---: | ---: |
| holds | 11 | 0 |
| fails | 1 | 0 |
| open, its spec is fair | 4 | 0 |
| open, the model is over the cap | 5 | 4 |
| open, proved by symbolic induction, which lists no states | 1 | 4 |

- Three rows go from projected to full, and one from projected to refuted. Five stay projected for other omissions,
  and no longer omit `refines`. The other 18 have the status and the scope that they had.
- The refutation of `increment_racy` contradicts no earlier claim. That one said that the states are safe, which still
  holds, and listed the refinement as omitted.
- `just corpus-compare` ran these rows. It compares each with the ledger, request by request, and the refutation with the
  ordinary check. [corpus.tsv](corpus.tsv) has the new rows, and the column `cli_refines` of the
  [ledger](../ledger/README.md) says what the CLI decides.
- `barriers::six` got a symbolic proof afterwards, from `v11_sym`. The CLI cannot find its certificate in time.

`States` are those of the ledger, `Before` is the status before refinement maps, and a request is `position.index`.

| Model | States | Before | Now | Requests | Other omissions |
| --- | ---: | --- | --- | --- | --- |
| `allocator_implementation::three_clients` | 17701 | unverified | unverified | `6.0` scheduling_allocator via `as_scheduling`: open, over the cap | fairness@5 |
| `braf::braf` | 6376 | unverified | unverified | `9.0` random_access_file via `as_raf`: open, over the cap | step_properties@8, symmetry@10 |
| `ewd840::ring_of_3` | 302 | verified-projected | verified-projected | `9.0` sync_termination_detection via `as_td`: open, fair spec | properties@7, fairness@8 |
| `german_control::two_nodes` | 1461 | verified-projected | verified-projected | `4.0` german_cmp_with_mutex via `as_cmp`: holds | symmetry@5 |
| `german_data::two_nodes` | 3390 | unverified | unverified | `5.0` german_control via `as_control`: open, over the cap | symmetry@6 |
| `increment_locked::two_threads` | 9 | verified-projected | verified-full | `2.0` increment_abstract via `as_abstract`: holds<br>`2.1` increment_racy via `as_racy`: holds | - |
| `increment_racy::two_threads` | 13 | verified-projected | refuted | `2.0` increment_abstract via `as_abstract`: **fails** | - |
| `increment_seq::seq_threads` | 9 | verified-projected | verified-full | `2.0` increment_abstract via `as_abstract`: holds<br>`2.1` increment_racy via `as_racy`: holds | - |
| `lock_hs::two_procs` | 28 | verified-projected | verified-projected | `4.0` lock via `as_lock`: holds<br>`4.1` peterson via `as_peterson`: holds | inductive@3 |
| `par_reach::mc` | 393 | verified-projected | verified-projected | `11.0` reachable via `as_reachable`: open, fair spec | fairness@10 |
| `paxos::one_acceptor` | 25 | verified-projected | verified-projected | `10.0` voting via `as_voting`: holds | symmetry@11 |
| `paxos::three_acceptors` | 3921 | unverified | unverified | `10.0` voting via `as_voting`: open, over the cap | - |
| `pcr_product::five` | 305 | verified-projected | verified-projected | `11.0` pcr_stages via `as_stages`: open, fair spec | properties@9, fairness@10 |
| `pcr_stages::five` | 83 | verified-projected | verified-projected | `9.0` pcr_clean via `as_clean`: holds | fairness@6, properties@8 |
| `peterson::two_procs` | 42 | verified-projected | verified-full | `3.0` lock via `as_lock`: holds | - |
| `scheduling_allocator::refinement` | 1690 | verified-projected | verified-projected | `5.0` simple_allocator via `as_simple`: open, fair spec | fairness@4 |
| `voting::three_acceptors` | 599 | verified-projected | verified-projected | `8.0` consensus via `as_consensus`: holds | symmetry@9 |
| `voting::three_ballots` | 6752 | unverified | unverified | `8.0` consensus via `as_consensus`: open, over the cap | - |
| `voucher_transaction::issue` | 4199 | verified-projected | verified-projected | `10.0` voucher_life_cycle via `as_life_cycle`: open, no states listed | - |
| `barriers::six` | 29279 | unverified | unverified | `6.0` barrier via `as_barrier`: open, no states listed | - |
| `ewd998::small_live` | >9002 | verified-projected | verified-projected | `12.0` async_termination_detection via `as_td`: open, no states listed | fairness@5, inductive@8, properties@11, rankings@13 |
| `ewd998::four` | >9002 | verified-projected | verified-projected | `11.0` async_termination_detection via `as_td`: open, no states listed | fairness@5, inductive@8, properties@10, rankings@12 |
| `ewd998::five` | >9006 | verified-projected | verified-projected | `10.0` async_termination_detection via `as_td`: open, no states listed | fairness@5, inductive@8, properties@11, rankings@12 |
| `ewd998::six` | >20000 | unverified | unverified | `10.0` async_termination_detection via `as_td`: open, over the cap | fairness@5, inductive@8, properties@11, rankings@12 |
| `ewd998_pcal::three` | >9000 | unverified | unverified | `10.0` ewd998::safety via `as_ewd998`: open, over the cap | fairness@9 |
| `paxos::three_ballots` | >9001 | unverified | unverified | `10.0` voting via `as_voting`: open, over the cap | - |
| `vote_proof::three_acceptors` | 6962 | unverified | unverified | `8.0` consensus via `as_consensus`: open, over the cap | - |

## What stays open

- Fair specs. A step simulation says nothing about their fairness.
- Every request of a model that only symbolic induction covers, or that is over the cap.
- `../v11/controls/refine/p1.py` checks the same list as `../v11/p1.py` does now. One of them can go.
