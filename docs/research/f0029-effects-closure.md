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
