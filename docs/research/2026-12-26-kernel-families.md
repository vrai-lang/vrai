# Unbounded families through the experimental kernel backend

At `c49123506`, the kernel proved one of 187 unbounded requests. It also
proved two of 214 integer ranges. An additional request with four open
inputs was incomplete. The [scope contract](../F0030-proof-direction.md)
keeps all three groups separate from the 294 fixed corpus entries.

## What was requested

I scanned all 294 identities in [corpus.tsv](../../formal/experimental/f0/frontend/cli/corpus.tsv)
and used the selected model's resolved bindings. For each assigned abstract
type or declared `Int` or `Nat` input I made a separate local JSON request
to `spock prove` with `--backend kernel` and bare `--vary NAME`, leaving
other bindings alone. This includes integer settings as well as sizes.
For unset inputs I used the model's default joint request. No source
edits, supplied intervals, extra invariants or guesses from input names.

The 402 requests cover 213 models in 123 files. Each row in the counts
below represents a distinct source, model and varying domain with the
model's own duties. A second proof method adds no row. The three proofs
exited 0. The 399 incomplete requests exited 15 and established no
counterexample. These are experimental observations from the checkout
build on Linux, with the ordinary budgets and the CLI's axiom audit.

## Every positive atom count

All 187 requests ask for the domain `1..`, with no upper bound. They cover
116 models in 70 files. `tcommit::three_rms` proved fault freedom and
`State::consistent` for every `RM` count by symbolic preservation, with
no extra inductive clauses or omissions.

The following 138 requests stopped before the safety methods. The counts
use the first reported obstacle. A resource failure gives no conclusion
about what the reader or the proof could establish with more time.

| Obstacle | Families |
| --- | ---: |
| The claim permits an atom name the linker rejects | 48 |
| A name used by the environment no longer resolves after replacing the atoms | 21 |
| The model and type pair selects two or three lists across files | 18 |
| Lean reached its heartbeat limit during reduction | 17 |
| The reader proof could not establish the constant environment after relabeling | 15 |
| Module admission could not resolve a name | 5 |
| The reader proof could not establish the compiled program after resizing | 5 |
| The model inherits the binding and has no direct atom list | 3 |
| The reader did not obtain a start | 2 |
| Deep recursion | 2 |
| Assumptions alone, no state safety request | 2 |

For each of the 48 name conflicts I checked in Lean that a singleton list
passes `FamilyStatementV11.fresh` and that `prepare` on `withAtoms`
returns `modules: ambiguous atom`. For example, `main` is a spec in
`voucher_life_cycle::three_vouchers`. The claim requires the model to load
for **every** fresh list, including this one. Excluding reserved names
would change that quantifier. The proof methods leave it intact.

For the 21 binding failures, I evaluated `domains` on the original graphs.
It found two lists in 15 cases, three lists in three cases and none in
the three inherited cases. For the 20 kernel application type mismatches
I checked the proposed equations individually using definitional equality.
The first failing premises of `read_atoms` were `consts` (15) and
`compiled` (5, all in the two disruptor files). These are failures to
establish the translation, before any invariant could help.

The remaining 48 refusals reached the safety methods. Where both methods
failed, the table uses the first symbolic preservation obstacle.

| Obstacle | Families |
| --- | ---: |
| State fields with declared ranges | 12 |
| State or step constraints | 10 |
| A map keyed by a different type | 9 |
| A state type with no supported shape | 9 |
| A set with no symbolic representation | 3 |
| A constructor with arguments outside the supported kinds | 3 |
| An unsupported expression | 1 |
| Clauses insufficient to rule out deadlock | 1 |

## Checked integers and joint requests

The 214 individual integer requests cover 136 models in 80 files. All
have a finite upper endpoint. Where multiple diagnostics were present,
the table groups the range cardinality diagnostic first, then the first
remaining obstruction. This avoids double counting a binder failure and
a range failure on the same input.

| Obstacle or result | Families |
| --- | ---: |
| Requested interval starts at the signed minimum, outside the nonnegative reader | 137 |
| A range can exceed the reader's 16,777,216 elements | 32 |
| Binder budget | 9 |
| Constraints | 8 |
| Assumptions alone | 7 |
| Missing or ambiguous model binding | 4 |
| A guard can fault in the proof obligations | 4 |
| Preservation failed | 3 |
| No uniform initial path | 3 |
| A type bound depends on the varying number | 2 |
| Deep recursion | 2 |
| 600 second timeout (`btree`, `MAX_OCCUPANCY`) | 1 |
| Proved by induction | 2 |

The two proofs vary `STOCK` over `0..=9223372036854775807`. Both check
fault freedom, conservation and `within_stock`. Both use author-supplied
`inductive` declarations, reported separately from checked duties.
`natural_stock::two_units` supplies conservation (`inductive@4`).
`stock_ledger::conserved` adds nonnegativity (`inductive@6`) and fixes
`RETURN_UNIT=true`. Trimming a signed request to a nonnegative interval
would prove a different claim.

### Guard faults and initial paths

At `76a2731f9` all seven original requests still stopped. All four
guard failures have a reachable checked addition that overflows.

* In `coffee_can`, the three models vary `MAX_BEAN_COUNT` from 1 to
  `2^63 - 1`. At `2^62`, `init` may choose that many black beans and
  that many white beans independently. The first comparison evaluates
  `black + white` before the guard can reject the pair. This is a source
  calculation. The engine cannot list that range.
* In `real_time_hour_clock::mc`, start at hour 1 with `now = t = 0`
  and advance to 0. The guard evaluates `2 + RHO`. The engine reports
  overflow there at both `2^63 - 2` and `2^63 - 1`. At `2^63 - 3`
  it reaches the model's temporal violation instead.

The CLI exercise `just prove-scopes` checks the boundary in the can and
the two engine errors in the clock. A failed induction obligation alone
does not establish reachability. A candidate trace at one number cannot
refute the range unless the kernel checks it at every number.

The other three requests stop earlier, while looking for one initial
path valid throughout the range. `bakery::two_procs` chooses maps whose
values range up to `MAX_NAT`. `braf::braf` recursively pads a buffer to
`BUFF_SZ`, and `majority::three_values` recursively builds the set of
sequences up to `BOUND`. None reaches the guard check.

### Joint request

The sole joint request was `ddmin::ddmin_unbounded`. It leaves
`MAX_ATTEMPTS`, `ORACLE_KIND`, `INITIAL_LEN` and `BUDGET` unset.
The kernel requires one open input and refused this request.

## Extending symbolic preservation

Declared ranges were the largest group to reach a safety method. The new
proof splits those controls while leaving both data and size symbolic.
It checks initialization, range membership, the declared invariants and
all outgoing branches, including deadlock when requested. It uses one
arbitrary payload per control case and a new variable for each choice
over the open type. Returning outside the cases fails the proof. There
is no added invariant search or change to the family statement.

I reran all 12 requests against the change and matched their request
digests to the baseline. Two changed from exit 15 to exit 0. Both use
`--vary Data` and establish fault freedom and deadlock freedom for
every positive size, with no omissions and no extra invariant.

| Source and model | What Lean checked |
| --- | --- |
| `asynch_interface::three_data` | All four combinations of the two handshake bits, with an arbitrary value |
| `channel::three_data` | The same obligations inside a nested record |

The other ten still exit 15. The eight `elevator` requests and one
`btree` request have bounded containers outside the scalar cases.
`fifo::three_messages` has a state constraint. The comparison covers
only the 12 affected requests. Neither the baseline nor this rerun
changes the fixed corpus ledger.
