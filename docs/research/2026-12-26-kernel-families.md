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

### Partial maps and an open deadlock goal

At `0e23929a9`, the unsupported expression was in
`seat_reservations::first_booking_wins` with `Seat` varying. The map
starts empty. The old symbolic rule required a value at every key.
Checking an arbitrary list of entries establishes fault freedom for
every positive seat count. The model disables deadlock checking.
`State::bookings_kept` is a step property, omitted by the state claim,
so the request remains incomplete.

In `two_phase_btm::three_rms`, consider one resource manager in
`Aborted` with its program counter at `Done`. Let the primary be in
`Abort` at `Done` and the backup at `BTS`. The declared consistency
clause holds. Neither finished process can move, the backup requires
`Hidden`, and termination requires the backup to be done. Spock reported
deadlock when initialized in this state in a separate one-manager copy.
This rules out deriving progress from the clause alone. Reachability
from the source initializer remains open. Of the two survey requests,
one advances and neither newly proves.

### Preserving every prior binding

Four survey requests ask whether every key in the old map still maps to
the same value. All four come from `seat_reservations`. At `de8f6ff96`,
only `first_booking_wins` with varying `Seat` reaches an explicit omission
(`step_properties@5`). Varying `Guest` stops at the fixed key type.
Both requests for `booking_overwritten` inherit their atom declarations
and stop before the family reader can vary them.

The experimental `map_steps%` rule checks a single initially empty map,
two choices and insertion guarded by key absence. Its proof works for
arbitrary choice lists. The `v11_family` check recipe binds the rule to
the source with `readS` at the declared size and replays a two-step
violation when overwriting is allowed. No family request gains credit.

To cover the omitted setting, the atom-family statement would need a
step obligation for every fresh nonempty replacement list. For each
resized graph the checker would have to bind the exact source listing
(position, order and names), load its property table with `readS` and
prove the existing step verdict on that graph alongside state safety.
`FamilyClaim` currently uses only `readC`. Reusing the original table
could check the wrong domain after resizing. Checking only the new keys
or only map size would miss an overwrite.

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

The binder budget limits the values of a single source binder. The
number prover substitutes 7,130,582,946,013,377 to recognize uses of
the varying constant. All nine intervals include that value. At that
instance, `readC` returns a binder gap in `bakery`, `braf`, both `cat`
requests, `chang_roberts`, `game_of_life`, both `multi_paxos` requests
and `nbacc_ray97`. Each claim requires a successful read at every
instance, directly for `NumberClaim` and through `readS` for `CountClaim`.

Confirming the gap at an in-range value saves a second proof attempt
for the four requests starting at 2. The five starting at 0 already
stopped after the first attempt. All nine remain open. An out-of-range
probe cannot justify skipping the count proof. For example, the same
probe fails for `barrier::six` even though the count proof succeeds
for `N=1..16777216`.

After the half-open type bounds in `token_ring::six` are handled, the
two requests still fail the declared assumption `N <= M + 1`. Varying
`N` with `M = 6` includes 8. Varying `M` with `N = 6` includes 1.
Both witnesses use ordinary in-range arithmetic.

The two integer recursion failures are `binary_search::five_values`
and `quicksort::three_values`. Both allow `MAX_SEQ_LEN = 0`. To sample
the initial state at that endpoint, the writer calls a sequence
generator that stops at 1 and otherwise recurs on its argument minus
one. From zero every successful subtraction takes it farther from 1.
The writer can reject this sample before unfolding the recursion.
Both requests stay open. The diagnostic establishes no model violation.

The two proofs vary `STOCK` over `0..=9223372036854775807`. Both check
fault freedom, conservation and `within_stock`, and `stock_ledger::conserved`
fixes `RETURN_UNIT=true`. At `c49123506` the driver had exempted
`inductive@` omissions (`inductive@4` on `natural_stock::two_units`,
`inductive@6` on `stock_ledger::conserved`) instead of checking declared
`inductive` predicates; the family wrapper now expands declared `inductive`
predicates into the checked invariants through `InductiveStatementV11.Claim`,
so both models prove with zero omissions and `stock_ledger::conserved`
includes `State::nonnegative` in its proved duties. Trimming a signed
request to a nonnegative interval would prove a different claim.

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

### Three preservation failures

All three requests cover `0..=9223372036854775807`. At `b3e614485` the
number prover still left all three open. The installed driver asks for
safety throughout the interval or a violation throughout it.
`NumberClaim` itself takes a function of the number. These examples
rule out both uniform answers the driver tries.

* For `natural_stock::lost_unit` and `stock_ledger::lost_unit`, Lean
  checked safety at zero and a violation over the entire positive
  interval for each model. With no stock, neither action is enabled
  and deadlock checking is off. With positive stock, reserve a unit
  and lose it. The states in order are `(n, 0)`, `(n-1, 1)` and
  `(n-1, 0)`. The last state breaks conservation.
* For `die_harder::three_and_five`, Lean checked that `GOAL=0` breaks
  `not_solved` in the initial state. For `GOAL=6` the engine exhausted
  all 16 states without a failure in a copy with only that binding
  changed. Fill, empty and pour keep each jug within its capacity
  (3 or 5). The singleton Lean safety attempt at 6 stayed open.

The five successful Lean checks passed the axiom audit. These narrower
requests are diagnostic only. None counts as a result for the full range.

### B-tree deadlock obligation

For `btree::mc`, change just the phase of the initial state from
`Ready` to `GetValue`. The arguments remain `NoArgs`. At both endpoints
of `MAX_OCCUPANCY=2..=9223372036854775807`, Lean evaluation of
`readC` and `Program.look` gave 28 successors and no failure at the
actual start. At the modified state the type check and all five
invariants still passed, but there were no successors and the reader
reported deadlock. Only `get_value` accepts that phase and it requires
`KeyOnly`. The step that enters this phase, `get_req`, supplies it.

This is a counterexample to the deadlock obligation on the declared
invariant. It says nothing about a reachable failure. An induction
proof would have to exclude such states. The request stays open.

The original writer was expanding the step before asking whether every
state in the invariant could make progress. Checking the state duties
first exposes the missing obligation. The writer also reuses the hint
and searches concrete successors for a failure before reconstructing
terms along the candidate path. The same kernel check still has to
establish that trace for every number. On boat the number writer
returned open in 256 CPU seconds. The separate count fallback stopped
at Lean's heartbeat limit. Neither run changes the survey totals.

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

## Optional state fields

Of the nine requests that stopped at a missing shape, six first encountered
`Option`, two `Int` and one `Seq`. I reran the nine on Linux with the
option change based on `c2db710d0`. All nine request digests matched the
survey. Six advanced past the original refusal and **none newly proved**.

| Source and varying type | Requests | Next obstacle |
| --- | ---: | --- |
| `acp_nb_wrong` (Participant), `flash_with_mutex` (Node), `kvstore` (Key) | 3 | Symbolic preservation lacks a kind for constructors with arguments. Cutoff enumeration could not establish a bound for a step. |
| `key_value_store` (Key, small and medium), `kvstore` (Val) | 3 | A map keyed by a different type |
| `lost_update` (Proc, one and two processes) | 2 | Still missing an integer shape |
| `majority` (Value) | 1 | Still missing a sequence shape |

The family reader follows the source type through `Option<T>` using V11's
constructor order, an empty row for `None` and a single field of shape
`T` for `Some`. The existing cutoff proof can use these rows directly.
In the separate [reply map control](../../formal/experimental/f0/frontend/v11_family/controls/optional.spock),
Lean established a cutoff of two and proved fault freedom and the invariant
for every positive client count. With a write of `Some(false)`, Spock
found a violation in two states and the family proof failed preservation.
The CLI recipe `prove-scopes` exercises both cases.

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

## Set cardinality in symbolic preservation

I repeated the three set requests from this survey on the experimental
kernel route. All three request digests matched. One advanced and none
newly proved under the CLI counting rule. All three still exit 15.

For `museum_capacity::ticketed_entry`, varying `Visitor` over every positive
count now checks fault freedom, deadlock freedom and `State::fits`. The
reader still omits `symmetry@6`, so the result is incomplete. The proof
uses the source's declared bound on the number inside. It never restricts
the number of visitors. The CLI recipe `prove-sets` also checks an independent
cache example with no omissions. On temporary copies of the museum,
Spock found an invariant failure after weakening the guard and a deadlock
after removing the exit. Neither received a family proof.

Both `quorum_rational` requests still stop at the state with three sets.
There is a further obstacle even if all three sets become representable.
Initialization takes the powerset of the entire domain. At 55 nodes I
checked that the reader's program for each model evaluates the initial
action to a set budget gap. Spock also stopped during initialization with
a limit error on 55-node copies. The cutoffs differ. Lean's
`V11Core.opSubsets` accepts up to 54 elements and Spock's
`spock_engine/src/rt.rs` accepts up to 20. Neither observation is a
safety violation. Dropping large sizes would change the request.

The other three refusals in the constructor group involve variants with
payloads. The two `dijkstra_mutex` models need `Temp` and `two_phase`
needs `TMState` and `Message`. They need reasoning about tags and fields
even when those fields contain sets. The single-set proof does not apply.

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
