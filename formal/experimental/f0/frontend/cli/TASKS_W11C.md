# Step properties from the CLI to the release

Experimental and unsigned. This is what Wave 11C delivers on top of the statements and certificates of
[`v11`](../v11/TASKS.md): a model that sets `step_properties` now gets a claim that names them.

## What a result says

| Model | Statement | `scope.omitted` | `step_properties` in the result |
| --- | --- | --- | --- |
| does not set it | `SourceStatementV11.Claim`, as before | unchanged | absent |
| sets it, also to an empty list | `StepStatementV11.Claim` | without it | `{"position": 5, "names": ["bookings_kept"]}` |
| sets it, and no route covers it | `SourceStatementV11.Claim` | lists it, so it needs consent | absent |

- A safe claim is about every step from a reachable state within the constraints. That includes a step
  to a state that they exclude, and a step to itself never fails.
- A step that fails is `refuted` with `stepPropertyFalse` or `stepPropertyFault` and its slot in the list. The
  last state of the trace is the target of the step.
- If a state fails, the claim is that violation. It says nothing about whether the properties hold.
- `names` can be empty. Such a claim is true of every step because it asks nothing.

## The path

1. **Rust.** `hunt` keeps the listed properties and `verdict` maps `PropertyViolated` to a counterexample.
   The front end adds one more step property for each refinement, named `refines SPEC via MAP`. `listed`
   takes those out, so a failed refinement is no answer about step properties.
   `accounted` then compares a conclusion with the engine's reading of the model. If it neither covers the
   properties nor lists them as omitted, there is no verdict.
2. **Select** replays the engine's trace. The last step is judged before its target, as in the engine. The
   trace of a property that faults ends at the source, so the target is searched among its successors.
   Without an engine, Lean's search judges the steps too.
3. **Kernel.** A closure keeps its table and its slices. [`V11StepFast`](../v11_cert/V11StepFast.lean) shows
   that a table checked by slot covers every state within the constraints, and `heldslice` checks the steps out
   of the states of a slice. A failing step is one check, `brokenS`, on `edge.json`.
4. **Release** reads the properties from the source again, restates the claim and requires the
   theorems of its route. The packet only says whether the claim covers them.

| Evidence | Route | Theorems that the audit requires |
| --- | --- | --- |
| closure, at most 32 states | `whole` | `closed_safe`, `Tree.safeS`, or `closedC`, `Tree.safeSC` |
| closure, more states | `slots`, `slotsC` | `Fast.safe`, `Fast.safeS`, or `FastC.safe`, `FastC.safeS` |
| trace to a failing state | `spansC` | `replayedC`, with constraints or without |
| trace to a failing step | `edge` | `brokenS_sound`, `violationS` |
| symbolic invariant, no states | `symbolic` | `Sym.safe` and `Sym.safeS`, with `AroundS`, `boundS`, `readS_of`, `judge_starts` and `holds_within` |

All of them also need `StepStatementV11.claim` and `readS`.

## Exit gates

| Gate | Result |
| --- | --- |
| `seat_reservations::first_booking_wins` | verified-full, 9 states |
| `barrier::six` | verified-full, 64 states by slot |
| `seat_reservations::booking_overwritten` | refuted, step slot 0, 3 states |
| `history_idioms::ship_held_step` | refuted, step slot 0, 5 states |
| Cap | 2,000 states with a step property are proved and 2,001 give `limit: state count` |
| `coffee_can::thousand_beans`, 501,500 states | verified-projected by symbolic induction, both step properties covered |
| The same with a broken property or step | unverified, and the kernel rejects the real certificate for the broken property |

## The 41 rows

These are the outcomes of the proof ledger whose claim left `step_properties` out. 14 left out nothing else.
`Other omissions` are still omitted, and need consent as before.

| Change | Rows |
| --- | ---: |
| projected to full, every step holds | 12 |
| projected to full, the setting lists none | 1 |
| projected as before, every step holds | 6 |
| projected as before, the setting lists none | 5 |
| projected to refuted, a step fails | 7 |
| refuted as before, a state fails first | 6 |
| unverified as before | 4 |

- The 13 new full claims are all but one of the 14. The other is `ddmin::ddmin_protocol`, over the cap.
- The 7 new refutations contradict no earlier claim. Those said that the states are safe, which still holds, and
  listed the property as omitted. Every one of these models has an `expect`, which is never evidence.
- 10 rows have an empty setting: the 6 above, and 4 of those where a state fails. No step was checked for them.
- `braf::braf` has a property that the v1.1 loader cannot read. With consent it falls back to the older
  claim, and then to the state limit. The other 3 are over the cap.

| Model | Before | Now | Step properties | Other omissions | Added obligation | Evidence |
| --- | --- | --- | --- | --- | --- | --- |
| `examples/seat_reservations::first_booking_wins` | verified-projected | verified-full | bookings_kept | - | every step | closure, 9 states |
| `examples/seat_reservations::booking_overwritten` | verified-projected | refuted | bookings_kept | expect@7 | refuted | trace, 3 states, step slot 0 |
| `examples/sequence_window::wrap_safe` | verified-projected | verified-full | sequence_advances | - | every step | closure, 3 states |
| `examples/sequence_window::clamped_sequence` | verified-projected | refuted | sequence_advances | expect@5 | refuted | trace, 3 states, step slot 0 |
| `examples/snapshot_order::two_views` | verified-projected | verified-full | held_stays_put | - | every step | closure, 5 states |
| `examples/snapshot_order::both_orders_reachable` | verified-projected | verified-projected | held_stays_put | properties@4 | every step | closure, 5 states |
| `examples/snapshot_order::seek_capture_first` | refuted | refuted | held_stays_put | expect@5 | a state fails first | trace, 3 states, invariant slot 1 |
| `examples/snapshot_order::seek_publish_first` | refuted | refuted | held_stays_put | expect@5 | a state fails first | trace, 3 states, invariant slot 1 |
| `examples/write_options::seek_equal` | verified-projected | refuted | no_pair_after_equal | expect@5 | refuted | trace, 4 states, step slot 0 |
| `examples/write_options::seek_changed` | verified-projected | refuted | no_pair_after_changed | expect@5 | refuted | trace, 4 states, step slot 0 |
| `specs/acp_nb::two_participants` | unverified | unverified | - | fairness@3, properties@6 | none | refused: limit: state count |
| `specs/barrier::six` | verified-projected | verified-full | barrier_property | - | every step | closure, 64 states |
| `specs/braf::braf` | unverified | unverified | - | symmetry@10, refines@9 | none | refused: limit: state count |
| `specs/coffee_can::hundred_beans` | unverified | unverified | - | fairness@5, properties@6 | none | refused: limit: state count |
| `specs/ddmin::ddmin_monotone` | verified-projected | verified-projected | monotone | properties@8, fairness@9 | every step | closure, 170 states |
| `specs/ddmin::ddmin_stateful` | verified-projected | verified-projected | monotone | properties@8, fairness@9 | every step | closure, 5 states |
| `specs/ddmin::ddmin_dual_minimal` | verified-projected | verified-projected | monotone | properties@8, fairness@9 | every step | closure, 15 states |
| `specs/ddmin::ddmin_tight_budget` | verified-projected | verified-projected | monotone | properties@8, fairness@9 | every step | closure, 72 states |
| `specs/ddmin::ddmin_protocol` | unverified | unverified | - | - | none | refused: limit: state count |
| `specs/ddmin::ddmin_protocol_tight` | verified-projected | verified-full | step_monotone | - | every step | closure, 30 states |
| `specs/ddmin::ddmin_protocol_singleton` | verified-projected | verified-full | step_monotone | - | every step | closure, 1 states |
| `specs/history_ghost_map::clean` | verified-projected | verified-full | ship_needs_fresh_sig | - | every step | closure, 66 states |
| `specs/history_ghost_map::stale` | verified-projected | refuted | ship_needs_fresh_sig | expect@6 | refuted | trace, 5 states, step slot 0 |
| `specs/history_idioms::clean` | verified-projected | verified-full | s_ship_from_ready, s_ready_from_signed, s_pd, s_hist | - | every step | closure, 53 states |
| `specs/history_idioms::clean_native` | verified-projected | verified-projected | none listed | properties@11 | vacuous | closure, 24 states |
| `specs/history_idioms::naive_prev_distinct` | refuted | refuted | none listed | expect@11 | a state fails first | trace, 3 states, invariant slot 0 |
| `specs/history_idioms::skip_native` | verified-projected | verified-projected | none listed | properties@11, expect@12 | vacuous | closure, 24 states |
| `specs/history_idioms::skip_ghost` | refuted | refuted | none listed | expect@11 | a state fails first | trace, 3 states, invariant slot 0 |
| `specs/history_idioms::skip_step` | verified-projected | refuted | s_ready_from_signed | expect@11 | refuted | trace, 2 states, step slot 0 |
| `specs/history_idioms::revise_ready_native` | verified-projected | verified-projected | none listed | properties@11, expect@12 | vacuous | closure, 24 states |
| `specs/history_idioms::revise_ready_ghost` | refuted | refuted | none listed | expect@11 | a state fails first | trace, 5 states, invariant slot 0 |
| `specs/history_idioms::revise_ready_step` | verified-projected | verified-full | s_hist | - | every step | closure, 77 states |
| `specs/history_idioms::ship_held_native` | verified-projected | verified-projected | none listed | properties@11, expect@12 | vacuous | closure, 27 states |
| `specs/history_idioms::ship_held_ghost` | refuted | refuted | none listed | expect@11 | a state fails first | trace, 5 states, invariant slot 0 |
| `specs/history_idioms::ship_held_step` | verified-projected | refuted | s_pd | expect@11 | refuted | trace, 5 states, step slot 0 |
| `specs/history_idioms::unhold_ship_native` | verified-projected | verified-projected | none listed | properties@11 | vacuous | closure, 24 states |
| `specs/history_idioms::unhold_ship_ghost` | verified-projected | verified-full | none listed | - | vacuous | closure, 59 states |
| `specs/history_idioms::unhold_ship_step` | verified-projected | verified-full | s_pd | - | every step | closure, 59 states |
| `specs/hour_clock::hc2` | verified-projected | verified-full | hc_nxt2 | - | every step | closure, 12 states |
| `specs/pcr_clean::five` | verified-projected | verified-full | preservation_property | - | every step | closure, 63 states |
| `specs/yo_yo::five_nodes` | verified-projected | verified-projected | no_new_source | properties@6, fairness@7 | every step | closure, 60 states |

The whole corpus was run again at `10a5e4b1a`, all 294 models. There are 178 conclusions, as before. 37 of them now
cover step properties, and each of those lost exactly that omission. The other 141 are unchanged in status, scope,
failure and length. `corpus.py` accepts a difference to the proof ledgers only if it is this one.

Five more models of the census set step properties and have no outcome in any ledger: `three_thousand_beans`,
`spock_cache_dst`, `spock_check_dst` and two named `four_replicas`. The first runs out of time, and the others are
over the cap.

The table is as the finite path left it. [Symbolic induction](#past-the-cap) has since decided `hundred_beans`, which it
lists as unverified, and `thousand_beans`, which had no outcome.

## Past the cap

11A's [`SymEdge`](../v11_sym/SymEdge.lean) proves step properties without a list of states. The registry
`symbolic.tsv` asks for such a proof with the option `edges=N`, where N is the entry of the setting. (The registry is
gone since. [README.md](README.md#symbolic-proofs) says what replaced it.)

- **Select** settles the scope without `step_properties` if the row has the option, and puts them in the packet.
  A row without it keeps the older claim, which lists them as omitted.
- **check.py** adds the second table to the inputs, one check that `init` runs through on it, and the pieces
  of `edgeCheck`. The final theorem is `Sym.safeS`.
- **Release** no longer refuses a symbolic proof about steps. It requires the theorems in the table above, and
  none that lists states.
- **Rust** can now read the hints of `v11_sym/templates`, which the four `voucher_transaction` models need. A conclusion
  must still name the properties that the engine reads.

| Model | States | Result | Was |
| --- | ---: | --- | --- |
| `voucher_transaction::{redeem,cancel}` | 4,199 | verified-full | limit: state count |
| `voucher_transaction::transfer` | 4,197 | verified-full | limit: state count |
| `nbacc_ray97::two` | 3,016 | verified-full | limit: state count |
| `fifo::three_messages` | 3,864 | verified-full-constrained | limit: state count |
| `voucher_transaction::issue` | 4,199 | verified-projected, a refinement is omitted | limit: state count |
| `coffee_can::hundred_beans` | 5,150 | verified-projected, both step properties hold | limit: state count |
| `coffee_can::thousand_beans` | 501,500 | verified-projected, both step properties hold | limit: state count |

The first five were full conclusions of the CLI before the cap.

## Limits

- A failing step is checked in one piece. A very long trace could reach the 120 seconds of its process, and then
  the result is unverified. The longest in the corpus has 5 states.
- If Lean has no verdict on a property, the claim falls back to the states, with consent. If the engine then finds a
  step that breaks one, even that claim is withheld, although it is true. The reason says only that the engine
  disagrees. A model with a symbolic hint is not searched, so there the engine withholds nothing.
- A hint can be a certificate of a failing step: `{"policy", "model", "step": ["false", 0], "states"}`, with the last
  state first and at most 2,000 states.
- A step that breaks a property past the cap gives no proof and no refutation. Only a trace refutes a model, and
  the binary does not search one that has a symbolic hint.
- `v11_cert/prove.py` still proves the older claim. Its ledger is about states, like that of `v11/`.
