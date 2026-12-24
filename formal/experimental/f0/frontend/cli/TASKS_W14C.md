# Temporal properties and fairness from the CLI to the release

Experimental and unsigned. Wave 14C connects [14T](../v11/TASKS_TEMPORAL.md) to the binary, the CLI and the audit. A result
can now say that an entry of `properties` holds under the model's fairness, or show a fair behavior on which it fails.
[README.md](README.md#temporal-properties) has the format of a result and the path of a job.

## The three targets

| Model | Result | Evidence |
| --- | --- | --- |
| `tide_ferry::recurring_windows` | verified-full | `holds [⟨3, 0⟩]`, scope `Full` |
| `consensus::live` | verified-full | `holds [⟨5, 0⟩]`, scope `Full` |
| `tide_ferry::windows_missed` | refuted, `propertyFalse` at 3.0 | Closed, Open, back to 0. `expect@5` stays an omission and needs consent |

Each runs from the binary through `Propose`, the kernel and `Release`, and back through `source_certificate.rs`.

## The 14 rows

From `just corpus-some`. It replaced these rows of [corpus.tsv](corpus.tsv) and no other. The ordinary check by the same
binary agrees with all 14, and with all three refuted ones on the property and the loop.

| Model | Before | Now |
| --- | --- | --- |
| `tide_ferry::recurring_windows`, `consensus::live`, `cat::{odd_boxes,even_boxes}`, `reachable::mc`, `pcr_stages::five`, `ddmin::{ddmin_stateful,ddmin_dual_minimal,ddmin_monotone,ddmin_tight_budget}` | verified-projected | verified-full |
| `tide_ferry::windows_missed` | verified-projected | refuted, 2 states |
| `real_time_hour_clock::mc` | verified-projected | refuted, 2 states |
| `sensor_trace::stale_at_start` | verified-projected | refuted, 1 state |
| `pcr_product::five` | omits `properties`, `fairness`, `refines` | omits `fairness`, `refines`: its property holds, and a fair refinement is open |

## Where the other properties stand

95 models still omit `properties`. This is what the reader of 14T says of their entries, read without a proof:

| Standing | Models | Of these verified-projected |
| --- | ---: | ---: |
| `unsupported`: a step, a binder, the past or branching time in the formula | 28 | 28 |
| `unfair`: a binder or an action with arguments in the fairness | 24 | 12 |
| `constrained` | 22 | 13 |
| `selected`, so that 14T has a meaning for all of them | 16 | 5 |
| `selected` and `unsupported` | 1 | 0 |
| Not read: `coffee_can` lists every start (3 models), `token_ring::six` is past the set budget | 4 | 2 |

Of the 16, ten have no closure of at most 2,000 states here. `queens_pluscal::four` fails an invariant first. The other
five, `ewd840::ring_of_3`, `span_tree::five_nodes`, `sync_termination_detection::seven`, `yo_yo::five_nodes` and
`yo_yo_pruning::five_nodes`, are where a limit below decides, and they keep their projected claim. The table leaves out
22 rows that omit `fairness` and have no `properties`, because fairness alone claims nothing, and 11 whose scope was never
read. Before this wave 109 rows omitted `properties`; the 14 above are the difference.

## Limits

`budgetSet`, the fuel, the cap of 2,000 states and the 33 pinned inputs are as they were. New ones, all in
[Select.lean](Select.lean), are about cost and not about soundness:

- At most 512 states for the search of a proof. It was a time at first, and then `pcr_product::five` had its property or not
  depending on the load of the host. Now the claim does not depend on it, except through the CPU budget that every job has.
- At most 1,000 arcs for one product. The kernel computes a product in one piece. `ewd840::ring_of_3` with 3,851 arcs and
  `sync_termination_detection::seven` with 7,434 run out of 8 GB. Both `yo_yo` models do with 169 and 256, where the states are
  large. The next step would be to split `proves` into theorems, as the closures are.
- If a proof with properties fails or runs out of a budget, the job runs once more without them.

## The engine's words

The binary asks its engine about each property apart, and Lean never believes the answer. Two things were needed:

- `holds` is not enough. The engine says that an invariant holds also where no fair behavior goes on from some state
  (`trapped_invariant`), and 14T gives no credit there. So with fairness the binary asks once more, with a formula that is
  true everywhere, and the word is `unclosed` if that fails.
- The front end adds a property for each fairness clause of a refined spec, and one for its start. `Model::properties` leaves
  them out, or the indices would name other entries.

## Checks

| Check | Result |
| --- | --- |
| `v11/pins.py`, `test_pins.py` | 33/33 inputs, 2/2 signed inventories; 2 tests |
| `f0` `just cache-test` | 6 of 6 |
| `cargo test -p spock-cli --bin spock source_certificate` | 32 pass, 6 of them new, with both experimental features |
| `cargo clippy -p spock-cli --no-deps --all-targets -- -D warnings` | clean, with one feature and with both |
| `cli/exercise.py` | every group passes |
| `v11/controls.py` | 518 of 518, 4 of them about the temporal statement |
| `v11/controls/temporal` | 427 of 427 |
| `v11/p1.py` | the six lists match; only `p1_temporal.json` changed |

The package is `spock-cli`, so `cargo test -p spock` finds nothing. The new groups of `exercise.py` are `temporal`,
`temporal_receipts`, `temporal_boundary` and `temporal_slices`:

- 46 models have the expected outcome, five of them corpus sources with another fairness.
- 24 receipts that were changed on their way to the binary are withheld: 21 with another digest, lasso, property or scope,
  and three that claim credit where no fair behavior goes on.
- The kernel rejects 21 lassos, proofs and claims, the audit refuses 18 packets and proofs, and 7 wrong words of the
  engine lead to no claim about a property.

## What to know in a review

- **Routing.** A model with `properties` takes this path by itself, inside `--experimental-source-certificate`, which stays
  behind its Cargo feature. There is no option of its own. The three targets need that, and nothing else reaches it.
- **Two verdicts changed sides.** `real_time_hour_clock::mc` and `sensor_trace::stale_at_start` were projected with their
  property omitted. The ordinary check fails both, on that property.
- **Names.** `Asked`, `Judged`, `judgedOf` and `follows` of 14T clashed with `V11Assume`, `v11_sym` and `V11Span` in one job. They
  are `AskedT`, `JudgedT`, `judgedOfT` and `carries` now. This changed `TemporalStatementV11.lean`, and with it the digests
  in `p1_temporal.json`. The statement says the same.
- `V11TemporalFast` is new, and it is in the library of the CLI. It has two theorems, and no statement rests on it.
- `V11TemporalSearch` is in `searchModules` of `V11Audit.lean`, and a control imports it to see the audit refuse.

## What stays open

- The gaps of 14T in the table above: parametrised fairness, formulas about steps, binders, constraints, symmetry.
- A product in several theorems, for the five models at a limit.
- Properties of symbolic proofs, and of handled and generic models.
- A sweep of all 294 models. The counts in [README.md](README.md#measured-results) are from before this wave.
