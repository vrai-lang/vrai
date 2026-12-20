# Independent source closure for the 625-state effects models (#553)

## Inputs and trust boundary (CP1–3)

This experiment checks the two original corpus graphs under the source
semantics at `b087e4eef`. Admission is under separate review. These are
neither installed effects receipts nor claims of correspondence with Rust.
No substitution theorem, production checker, lowering or search certificate
enters the proof.

The merge has scaling `ee5f061bf` as its first parent and the effects
pilot as its second. `formal/experimental/chunks/effects.rev` selects that
second parent. Staging reads its exact source modules from Git in a fresh
directory. This requires the merged history locally. It keeps the installed
B3 source pins and checker on the reviewed scaling baseline. The original
import firewall and its self-tests run before compilation. The only external
input tool is `surface_ast_dump`. Each corpus file must match the merged
source, and the canonical export must reproduce the corresponding
`source_graph%` definition byte for byte. The two definitions are extracted
without importing the admission fixtures. As in the earlier pilot, the
theorems are about the decoded graphs. Export and decoding identify the
input, and are outside the kernel proof.

Use `just experimental-effects-inputs RUNNER EXPORTER OUT` in
`formal/experimental/chunks` with absolute paths to the fleet lane runner,
exporter and a fresh output directory under `/private/tmp`. Lean is stock
4.37.0, one guarded process at a time. The exporter used here had SHA-256
`7bf50b2076c23b486ae1d55edbebd0102d64389804ef8d6ec73949e9b63160eb`.

| Model | SHA-256 of canonical graph |
| --- | --- |
| `two_counters.m` | `2eae0e01ea7900c77bc51c38cab9bd8029610a1a4835ca668d0f720bdc6f8f0a` |
| `init_order.m` | `5d0e3b8206bdc7c0bf52ebaf37ccdb440059dbbc1e27d9b11b337db9c15181ab` |

`SemChunks` and `ChunkPlan` are unchanged from `7e5c25050`.
`check_eq` splits off the starts, and `parts` splits the remaining
conjunction without narrowing the successor cover. The original
`diagnose` still evaluates step faults and predicates. Bounded keys now
contribute to the generated check. For each graph the kernel proved that
loading gives exactly the singleton all-zero start, with the two cells
keyed by 0 and 1, the only slot is generated, that slot holds at the
start, and diagnosis is clean. All four printed axiom sets contained only
`propext`, `Classical.choice` and `Quot.sound`.

Executable preflight found identical counts for both models. Each had
625 rows, 3,750 raw step candidates, 3,125 edges after per-state
deduplication and 2,484 edges crossing the 79 blocks proposed at budget
112. The raw count excludes the one start. Each of the 625 generated
checks held and executable `checkSafe` returned true. This probe is not
imported by the proofs. The 16 sequential runner calls including this
probe took 38.9 s of summed process wall time, peaking at 636 MiB RSS.
These are development measurements, with changing host load.

## First bounded-key closure (CP4–6)

`TwoClosure.lean` proves `checkSafe twoCounters "m" cover = true`.
The original `checkSafe_sound` yields `Safe`. The separate `count`
theorem proves 625 distinct rows. `mandatory` gives the original
`SourceSem.Closure` and, at **every member** of the cover, both
`Checks` and `generated = .ok (some (.verdict .holds))`. In particular
the case where the slot is absent has been excluded. Closure includes
the starts and every successor, so `reachable_mem` extends this to all
reachable states. No converse reachability claim is needed or proved.
These two models declare no user invariants and disable deadlock
checking. The meaningful obligations here include clean steps, handler
field bounds and the generated check of bounded table keys.

The search and planner are untrusted. Search proposes rows and sorts
them by reading integer leaves of record and table values as base-five
digits. The kernel checks that applying this projection to the cover
gives exactly `List.range 625`, which proves both size and distinctness
without pairwise comparison of all the nested records. For closure,
the projection only proposes an index. For **every** source successor
`w`, `indexedAt` checks `cover[position w]? = some w`, including field
names, table keys and values. `checkedRows` derives membership by
`List.mem_of_getElem?`, independently of the projection or the
distinctness theorem. It also requires the original clean diagnosis.

The unchanged `finish` and `prepend` consume these proofs. There were
78 blocks of eight rows, then the **entire** residual suffix, in this
case one row. An empty or truncated schedule would leave a larger
suffix. The diagnostic counted 3,125 successor edges, 1,812 crossing
blocks in this order. The earlier 2,484 count used discovery order.
The counts describe the schedule. No edge list or count is trusted.

Use `just experimental-effects-two RUNNER EXPORTER OUT` for a clean
19-module replay. The guard runs one stock Lean process at a time, after
all three load averages fall below 14. The development check reused
the 15 matching prerequisites from CP3 and ran the four new modules
sequentially. The count, closure, safety and mandatory-check endpoints
used only the three standard axioms above. Staging rejected both a
different exported graph and a planted import of `SemEffectControls`
in the indexed checker. The sub-4 GiB target awaits quiet-host
measurement. The admission and substitution work remain separate.

## Second graph and rejection controls (CP7–12)

`OrderCover` and `OrderClosure` import neither the first cover nor its
proof. They instantiate the same proposal and proof functions on
`init_order.m`. No checker, planning, ranking or proof rule changed.
The second set of four endpoints proves the same statements on its own
input. Only the control module compares the two independently quoted
covers. They are definitionally equal. Both proofs check all 625 rows,
including the final row, and both diagnostic edge counts agree.

| Control | Kernel result |
| --- | --- |
| Remove row 125 from each cover | The singleton start remains. Its actual `bump_left(1)` successor is absent. The indexed and ordinary start-row checks and `checkSafe` all reject. |
| Replace that successor's second table key with 2 | All 625 proposed positions still match. The full-value comparison and `checkSafe` both reject. |
| Append key 2 to the valid keys 0 and 1 | Every one of the five successor lookups succeeds. The generated check fails and diagnosis is `predicateFalse 0`. Both row checks reject. This is a synthetic row, with no assertion of reachability. |
| Interchange the initial field assignments | Ordinary `add(0)` leaves an unobservable swap. In two scratch exports of `init_order`, `add(1)` makes the result observable. The first graph starts with right 1, the second with left 1. Each loads cleanly and rejects the other's singleton in `startsIn`. |

The controls import no closure proofs. Neither closure imports a control.
The five control endpoints used only the standard axioms above or none.
The two scratch sources keep the original constructor order and literal
field order. Only the call argument, then the assignment of its returned
instance, differ. They are outside the corpus and provide no admission
evidence.

### Guarded development runs

| Module | Kernel type checking of `closed` | Process wall | Process peak RSS |
| --- | ---: | ---: | ---: |
| TwoCover | | 2.97 s | 585.4 MiB |
| TwoClosure | 71.1 s | 72.12 s | 1,025.6 MiB |
| OrderCover | | 3.03 s | 585.7 MiB |
| OrderClosure | 72.5 s | 73.78 s | 1,030.9 MiB |
| EffectControls | | 3.95 s | 847.9 MiB |

These are observations from the individual guarded checks, with the
matching prerequisites reused. Both closure processes started with
one-minute load below 14. Longer averages were elevated, so the table
does not establish a quiet-host performance result. The profiler reports
kernel type checking for the scoped theorem. Wall and RSS are the
runner's per-process `wall` and `peak_bytes`, including elaboration.
There was no retry of the earlier over-limit monolithic closure.

For a clean 23-module run use
`just experimental-effects-cohort RUNNER EXPORTER OUT`. This includes
the first closure, the second closure and the controls. The recipe
stages into an absent output path and waits for all three load averages
to be below 14 before each leaf. The engineering target is below 4 GiB
per process. Review of admission and timing under that gate remain open.

## Rust row correspondence, CP1–4 (#553)

**Feasible for state values.** The two original models expose the handler
as a concrete, nested IR record at each field or map key. The existing
source representation can express all four locations. The missing case
is in the value reader. No new operational semantics is needed to compare
these states. This result covers neither allocation history nor equivalence
of the step functions. Admission and substitution remain separate.

The experiment starts at `fe747c2db`. The Rust tree and installed reader
sources match the scaling installation at `ee5f061bf`. The executable's
SHA-256 was `937992c51b29fa97b026057332b28ac275a3479bbb3c4e8c0b6ff8a0d68ece09`.
The exporter is the one identified above. Under `formal/experimental/chunks`
use the following recipes in order, with absolute paths and fresh outputs.

1. `just experimental-effects-rust-capture SPOCK RAW` runs each original
   file once, model `m`, one VM worker, no cache, POR, COI or packing.
   `spock_engine/src/search.rs` emits the executed program and, after a
   successful search, the complete frontier levels as tagged values
   through the experimental #273 observer. Each directory retains its
   source, invocation, output and unedited event stream. Both models have
   no user invariant. The strict receipt collector requires one. This
   experiment runs the ordinary search with observation enabled and
   leaves the collector and issuance gates unchanged.
2. `just experimental-effects-rust-inventory SPOCK EXPORTER RAW OUT`
   reads those observations. It checks the selection, invocation, settings,
   counts, unique rows and public outcome. A fresh `--ir-json` lowering
   exits before search and must reproduce the executed IR byte for byte.
   The inventory export agrees on constants and types. Its root is `.`
   and its module has the prefix `examples::effects::`. The pilot export
   uses the file's parent as root and an unqualified module name. The file
   path and complete AST including spans must agree, and the latter export
   must match the pinned graph. The output keeps the executed IR and every
   original tagged row in discovery order.
3. `just experimental-effects-rust-probe RUNNER MODULES OUT` uses the
   original installation's checker modules in a separate guarded stock
   Lean process. This is an executable diagnostic. It does not import
   those objects into the bounded-key source proofs.

Each search exited 0 with 625 distinct rows in 17 levels and 3,751
generated states counting the start. No checks were reported unchecked.
The 625 newline-terminated `#273 row` lines, including the event prefix,
have identical SHA-256 in both runs,
`db1a3c856e1a42e789f55b86093171b74ad96b46486430a23680c5d208693ced`.

| Input | Executed IR SHA-256 | Ordered program and cover SHA-256 |
| --- | --- | --- |
| `two_counters.m` | `77ae5de10436f8f6afa8d04b8a90a58dca94c42b24c29990f49b37d342d9287f` | `12984f3f723781d8dd44deb47aef8fa1ad07d7d770a202f5faca8257d852a54d` |
| `init_order.m` | `54155535d1580b5da15a8bf1e127f034b0918fb3093b80dff0371f2f2c956e34` | `8371c40783033001b62da82fff920efda934c45f1f70642b7ba78454bd98d7bf` |

### Where the existing reader stops

| Rust observation | Independent source value | Existing check |
| --- | --- | --- |
| `Struct(1, [left, right, cells])` | `State` with those three names in declaration order | `sourceState` checks the outer id and arity, then traverses the fields. |
| `Struct(0, [Int(n)])` in each direct field | The selected `Counter = Cell` binding, record `Cell` with field `n` | `scalar` accepts the integer and refuses the enclosing record. |
| Ordered `Map` of pairs with keys `Int(0)`, `Int(1)` and the same concrete record type | Parallel ordered key and value lists, one handler per key | `fieldValue` requires both keys and values to be scalar. Both values fail. |
| IR range endpoints are constant indices, key range 0 through 1 and value range 0 through 4 | `Node = 0..2` and `n: 0..=4` | IR typing alone does not establish bounds or exact key coverage. Keep the generated source check. |

`RustRowProbe` passed `CertifiedRun.readRows` (lossless JSON round trip
and `vtB`) and `CertifiedRun.good` on all 1,250 rows. In each case the
IR initializer returned exactly the first row. `coreRows` produced 625
values. `Pipeline.Lowering.bk` recursively translates records to tuples
and maps to pairs, erasing nominal tags. Keep the original IR values for
correspondence. `RustSearchRows.sourceState` refused every row, with all
three field refusals checked independently. No production reader changed.
Five scratch mutations with refreshed event digests were refused at
inventory time, covering a dropped row, duplicate row, duplicated JSON
member, COI enabled and substitution of the other executed program.

### Test that distinguishes crossed instances

Reading left, right, cell 0 and cell 1, the start and first successors
are `0000, 1000, 0200, 0010, 0001`. Swapping left and right changes 500
rows. Swapping the values at the two keys also changes 500 rows. Both
operations preserve the entire set of 625 states. A set comparison or
another closure proof alone could therefore miss a crossed conversion.

The next check must relate the two lists **position by position** before
any indexing permutation, in the style of `SameRows`. Check handler and
field names against the selected source binding, nominal ids against the
executed program, keys and values together and exact starts separately.
Then use the checked rows as the only proposed cover. A correspondence
control must change just one side while preserving the other. There is no
creation token in a Rust value. Exchanging indistinguishable instances
at the all-zero start, or just exchanging the identical row streams, is
unobservable. Bind the program and source separately and retain the
asymmetric initializer controls above. Observation, parsing and quotation
remain outside the proof. No effects certification claim follows.

## Ordered correspondence, CP5–8

The stock kernel checked `two_agree` and `order_agree` in
`rust/EffectFrontiers.lean`. Each `Agreement` names its own source graph,
selection, quoted IR program, original tagged rows, source rows and
reported count of 625. The two agreements use only `propext`,
`Classical.choice` and `Quot.sound`. There is no claim here that every
member is reachable or that the Rust and source transition relations agree.

* `EffectLayout` reads each graph through `load` and the IR constants
  through `SpockIR.Ctx.load`. It matches the selection, init and next
  names, State declaration, direct and keyed interface bindings, handler
  struct names and ids, ordered field names, and inclusive bounds after
  alias and constant evaluation. Each graph independently proves agreement
  with the same proposed layout. The supported slice requires bounded
  integer handler fields and full tables indexed by a bounded integer
  range. Sparse tables are outside this experiment.
* `EffectRows` compares the outer and inner ids, arities, bounded integer
  leaves and every consecutive key in the complete interval. It pairs each
  key with its value before constructing the two source lists. `SameRows`
  consumes one value on each side per constructor. `Agreement.raw`
  transfers both size and distinctness back to the Rust list. The first
  row must equal the sole IR start, and its paired source row must equal
  the sole source start. Structural equality from `Cert/Spock.lean`
  checks the IR start, including every nominal id.
* `quoteRows` only projects the retained rows. An untrusted inverse index
  maps a proposed base-five position to a discovery-order offset.
  `dense` checks the entire sequence of offsets against `List.range 625`
  separately for each cover. Neither list is reordered. No `reach`,
  `proposal`, earlier cover or earlier closure proof supplies states.

Eight kernel control theorems in `EffectRowControls` operate after input
quotation. They reject a missing last row, a repeated first row at the
same length, a handler id substitution that IR comparison considers
equal, missing, duplicate, reversed and out-of-range keys, and an alien
handler name with the same fields. They also reject copying the right
value over the left and swapping direct, keyed or direct-to-keyed values
across the stream. The individual crossed values are well formed.
Swapping the first two rows on **both** sides retains `SameRows` but
fails both initializers. The separate staging check rejected the other
program's packet despite the identical row streams.

Use `just experimental-effects-rust-rows RUNNER EXPORTER OBSERVED OUT`
where `OBSERVED` is the inventory directory from CP4. Staging pins the
two program-and-cover digests and recompiles the IR quotation and
structural equality declarations from source alongside the source pilot.
Those two extracts are pinned to their complete source file digests.
The CP4 probe and installed modules stay out of this 29-module build.
The first duplicate control decided distinctness on a long list and
peaked at 11.8 GiB. The replacement proves the immediate repetition
generically by head membership. It preserves the same refusal and the
whole final control module used 587 MiB in development.

The 29 modules rebuilt from source with no installed objects. All three
load averages were below 14 at each launch. Successful guarded process
walls summed to 35.40 s, including 11.52 s for both ordered frontiers
(peak 2,444.4 MiB) and 1.06 s for the controls (589.7 MiB). The initial
build stopped on two deprecated names for `ite` lemmas in
`Composed/Act.lean`. Only that unchanged dependency compiles with the
deprecation linter disabled. Warnings otherwise remain errors.

## Closure over the retained frontiers, CP9–12

`CapturedClosure` puts the ordered agreement, raw size and distinctness,
independent source safety and mandatory checks on the **same** lists.
Its `checked` field supplies a loaded context with exactly the observed
singleton start, a closure over the paired source values, and `Checks`
plus a present, passing generated slot at every row. The generic
`consume` theorem combines `Agreement`, `checkSafe` and `hasBounds`.
Neither a load gap nor an absent generated check can satisfy the result.

The only change to the earlier chunk tactic is an optional index name.
It defaults to `position` for the earlier sorted covers. Both new
instances use `index`, the checked inverse from CP8. Every successor
lookup still compares the full source value at the proposed offset.
The width planner, `indexedAt`, `indexedBlock`, `indexedTail`, `prepend`
and `finish` are unchanged. No sorting of the cover, second search,
transition certificate or special proof about a particular action
is used. The two new closure modules differ only in their inputs and
endpoint names. Neither imports the other or the controls. Staging
rejected a planted import of `OrderCover` in the row relation.

Each source check took 79 chunks, 78 of eight rows and the last of
one. The diagnostic counted 3,125 source edges, including 2,484 across
chunks in discovery order. The Rust count of 3,751 includes duplicates
and the initial state. The source count keeps each successor once per
origin. Removing the last row keeps the start but loses the successor
at index 624 from index 623. `lostSuccessors` proves
`checkSafe` cannot accept either truncated list. It checks the edge
and the failed indexed and ordinary row checks, independently of the
625-row count obligation.

### Reproduction and costs

In `formal/experimental/chunks`, use
`just experimental-effects-rust-cohort RUNNER EXPORTER OBSERVED OUT`
on the CP4 inventory. The 33 modules include both original source graphs,
the IR evaluator, the ordered row checks, both closure proofs and both
control modules. The recipe reads no installed Lean objects. In a new
proof directory I ran its leaves sequentially through `lane_lean.py`
with all three load averages below 14 before each launch. The following
figures use the scoped theorem's Lean type-checker profile and the
runner's wall and process peak. Compilation and diagnostics contribute
to the process figures.

| Module | Kernel type checking of closure | Process wall | Peak RSS |
| --- | ---: | ---: | ---: |
| EffectFrontiers |  | 11.07 s | 2443.8 MiB |
| EffectRowControls |  | 0.98 s | 588.6 MiB |
| TwoRustClosure | 102 s | 104.39 s | 1181.9 MiB |
| OrderRustClosure | 96.2 s | 98.76 s | 1189.3 MiB |
| RustClosureControls |  | 1.91 s | 851.7 MiB |

The sum of guarded process walls was 242.75 s. Total elapsed time
also depends on the time spent waiting for the host. The largest
process was the ordered row proof at 2443.8 MiB. The two closure
endpoints `two_captured` and `order_captured` and the control
`lostSuccessors` used only the standard axioms listed above.

These are experimental facts about the quoted programs, rows and
graphs under the pinned source semantics. Custody, program and graph
decoding, and quotation identify the inputs outside the kernel.
The experiment leaves production issuance untouched. Effects admission,
handler substitution and a proof that Rust executes the source transition
relation remain outside these results.

## Transition agreement on the captured covers (#553)

The next experiment compares the reference evaluator of the captured
IR program with the independent source evaluator on the ordered cover.
The Rust observer supplies the executed program and state inventory.
It supplies no trace of emitted edges. The theorem therefore concerns
these two evaluators on these inputs. It leaves Rust binary correctness,
handler substitution, effects admission and receipt issuance open.

`TransitionAgreement` includes the earlier `CapturedClosure`, so the
generated range check, initial row and complete independent source
closure are still required. The raw source initializer must return
exactly that singleton without a fault, even before deduplication.
The IR initializer must succeed with its paired singleton. The gate
excludes IR assumptions, symmetry, views, state and step constraints.
The theorem uses `SpockIR.Constraint` to establish that every state
and transition passes both filters.

For every recorded origin, `AgreedStep` requires the IR evaluator to
return the complete candidate list and the source to return a list
with the fault bit clear. An IR error drops partial results in the
reference semantics. A source run can retain candidates beside a
fault. Either case, a source gap or an evaluator limit prevents
agreement. There is no inference about which errors correspond on
other models.

The source value proposes a common row index for each pair of
candidates. Both full values must match the proposed rows, including
nominal ids in the IR. The kernel checks the entire list in order
with multiplicity. `SameRows.pair` and the equal cover lengths rule
out losing an origin at a zip boundary. Distinct source rows make
projection injective on this cover. Thus first-occurrence filtering
of the IR list corresponds to source `successors`, and an IR target
is enabled if and only if its paired source state satisfies `Follows`.
Splitting only the conjunction over origins allows destinations
anywhere in the original cover, including earlier and later chunks.

### CP8, two_counters

`two_transitions` proves agreement at all 625 origins, each with
six ordered candidates and five first occurrences. That gives
3,750 emitted candidates and 3,125 distinct directed edges. The
79 chunks include a final singleton. At the initial state the
ordered target indices are `[0, 1, 0, 2, 3, 4]` in the executable
probe. The kernel control `two_refusals` drops only the second
stutter, verifies that the shortened list equals the original first
occurrences and rejects it. It also rejects reversed order, a source
fault alongside the successful candidates, a source gap and each
IR error class.

Use `just experimental-effects-transitions-two RUNNER EXPORTER OBSERVED OUT`
in `formal/experimental/chunks` for a fresh 38-module replay. The
author run reused byte-matched inputs and compiled dependencies
from the earlier closure gate. The seven added module checks took
199.36 s wall in total. `TwoStepChecks` took 196 s in kernel type
checking, 196.48 s wall and 1,639.5 MiB peak RSS. `TwoTransitions`
took 0.45 s and 557.0 MiB. The endpoints used only `propext`,
`Classical.choice` and `Quot.sound`. Staging rejected a planted
`TwoRustClosure` import in the generic agreement module.

### CP12, init_order and a changed transition

`order_transitions` discharges the same obligations at all 625 origins
of the independently loaded `init_order` program and graph. It uses
the original discovery order, 79 chunks, 3,750 emitted candidates
and 3,125 distinct edges. The two new positive modules differ from
their CP8 counterparts only in inputs and theorem names. No shared
rule or proof changed. Staging rejected a swapped step-proof import
and an import of the negative control into the positive endpoint.

The control in `ChangedEdge` changes just the second call in the IR
for `State::bump_right` from `h.add(by)` to `h.add(0)`. The first call
still uses `by`. It supplies the very same 625 tagged rows and paired
source states. `stillClosed` and `sameStart` show that the earlier
captured closure, layout, initial states, filters and generated checks
still pass. The control makes no new search or claim about discovery
order for the mutant.

At origin 0, the source includes row 2 (right becomes 2) and excludes
row 25 (right becomes 1). The changed IR excludes row 2 and includes
row 25. Both steps succeed with equal counts before and after duplicate
removal. `changedDestinations` checks this witness, `differentRelation`
proves that transition agreement is impossible and `changedRefused`
checks that the whole comparison returns false. No packet digest
or inventory mismatch triggers this rejection.

Use `just experimental-effects-transitions RUNNER EXPORTER OBSERVED OUT`
for a 43-module replay including both source closures and their controls.
The author run reused the 33 earlier modules after matching their inputs
byte for byte. The ten added module checks took 425.48 s wall across
both checkpoints. This excludes staging, queue time and the earlier
closure build. The following figures are for the transition pass alone.

| Model | Step proof kernel time | Step proof wall | Peak RSS | Endpoint wall |
| --- | ---: | ---: | ---: | ---: |
| two_counters | 196 s | 196.48 s | 1,639.5 MiB | 0.45 s |
| init_order | 222 s | 223.03 s | 1,672.4 MiB | 0.70 s |

`ChangedEdge` took 2.39 s wall and 710.7 MiB. The new endpoints and
controls used only the three standard axioms. These experimental
theorems do not authorize issuance.
