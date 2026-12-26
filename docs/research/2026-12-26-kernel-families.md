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

## Fixed bindings that name atoms

At `294e59d17`, after the [free name rule](../F0030-proof-direction.md#free-atom-names-approved-26-december-2026)
changed, all 21 environment failures reproduced with the same request hashes.
They cover 17 models in 16 files. Each has a fixed binding that names an
atom of the type being varied. For example, `die_harder::three_and_five`
gives `Jug` the atoms `{j1, j2}` and binds `CAPACITY` to `{j1 -> 3, j2 -> 5}`.
Replacing just `j1` with `atom0` leaves the map looking for `j1`.

For each request, Lean checked that replacing the missing atom alone with
`atom0` preserves the original size, passes `fresh` and makes `readC` fail
on the original name. This contradicts the load required by
`FamilyClaim.every` before safety is considered. Renaming the fixed
bindings too would change the requested family.

The reader now checks a single free renaming before reporting this cause.
Its temporary names avoid even the original atoms, so an atom named
`atom0` cannot hide the dependency. No request in this group can advance
to a safety method under the current claim. A failed load earns no proof
and supplies no reachable violation.

## Maps whose keys stay fixed

The experimental symbolic method can split a map by the subset of keys
present, in the reader's key order. It takes the finite key domain from
the declaration. For integer keys it tries the literal integers in a
direct initializer. These are candidate slots only. Initialization and
every return must fit the cases, so a missing key cannot silently discard
a write. Each occupied slot projects its own arbitrary value from a
symbolic state. The proof checks the actual program at every positive
size. The number of subsets grows exponentially in the fixed key count.

I reran the nine requests from the map row above on macOS. All nine
request digests matched the survey. All nine passed that first obstacle
in symbolic preservation, one checked a new duty and none changed from
exit 15 to exit 0. The cutoff method is unchanged.

| Source | Varying type | Requests | Result |
| --- | --- | ---: | --- |
| `seat_reservations` | `Guest` | 1 | Fault freedom in all four occupancy cases. The step property `bookings_kept` remains omitted. |
| `wait_for_deadlock` | `Tx` | 2 | The integer-keyed holder map is followed by a waiting map keyed by the varying type. The two representations cannot yet be combined. |
| `flash_with_mutex` | `Data` | 2 | A set in the directory needs a representation. |
| `key_value_store` | `TxId` or `Val` | 4 | A set of transactions needs a representation. |

## Sets over a fixed element type

Four of the six requests that reached a set field have a fixed element
domain. Symbolic preservation now takes its powerset from the reader,
subject to the existing binder budget. It checks the element type through
nested declarations first. The concrete list used to mark the varying
type cannot serve as a fixed universe. Set membership and map key presence
vary independently across cases.

I reran all six on Linux. All request digests matched the survey. Four
passed the set obstacle and none gained a complete proof. All exited 15
with no checked duties.

| Source | Varying type | Requests | Result |
| --- | --- | ---: | --- |
| `key_value_store` | `Val` | 2 | The cases now include every subset of transactions. The method could not establish `tx_lifecycle` for arbitrary control cases. |
| `flash_with_mutex` | `Data` | 2 | Both directory sets range over fixed nodes. Constructing the combined cases reached Lean's 200,000 heartbeat limit. |
| `key_value_store` | `TxId` | 2 | The set of open transactions varies with the requested domain. |

The independent [queue control](../../formal/experimental/f0/frontend/cli/fixed_set_map.spock)
in `prove-scopes` combines four pending sets with four map key patterns.
It proves fault and deadlock freedom for every positive payload count.
With clearing removed, Spock reaches a full queue after two sends and
the family method refuses the deadlock obligation.
