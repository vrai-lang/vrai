# F0029 and #553, chunked independent source closure

## Checkpoint 6 of 12

The stock kernel checked `SourceSem.Safe countersPilot "good"` on a
70-row cover with distinct rows. The result applies to every reachable
source state, with no search depth in the theorem. The 625-state effects
models stop at a gap in the independent semantics. Neither has a safety
verdict here.

This experiment starts at main `f43eaed74`. The pilot adapts the suffix
split and work estimate in
[CertificateChunks.lean](https://github.com/vrai-lang/vrai/blob/2bb1cc32a4b1fc6a414c54ab92fc6a47826cca81/formal/experimental/f0029/CertificateChunks.lean)
to the [independent checker](https://github.com/vrai-lang/vrai/blob/4aed37b034d184d691723fc284d95d122cd454aa/formal/experimental/semantics/SemCheck.lean).
The two modules are on other branches. Only the independent checker and
its dependencies are needed to run the experiment.

## What the kernel checks

1. `SourceSem.Chunks.check_eq` factors the
   original `checkSafe` Boolean for **any** graph, selection and cover.
   Load must succeed and all initial states must be in the cover. Every
   row must have all successors in that same cover and
   `diagnose ctx v = .ok none`. A gap cannot pass just because the
   successor projection is empty.
2. `parts` splits the remaining list at any width by equality. `prepend`
   checks one prefix and requires a proof for the suffix. The tactic
   checks the entire residual suffix in its last call, even if the
   supplied schedule is short or empty. The split never changes the
   destination set or restricts an edge to its own block.
3. `ChunkPilot` quotes a proposal from `reach` with fuel 256 once and
   proves its size and distinctness. `ChunkWhole` and `ChunkSplit`
   independently prove the same `checkSafe ... cover = true` by
   `decide +kernel`. Neither imports the other or the effects pilot’s
   `counters_safe` proof. The chunked theorem implies `Safe` by
   `checkSafe_sound` and `Checks` at each reachable row by
   `closedSafe_closure` and `closure_mandatory`. This includes a clean
   step, freedom from enabled deadlock, the generated range check when
   present, and every invariant request occurrence.
4. `omission` in `ChunkMissing` removes zero-based row 8. The kernel checks
   that 69 rows remain, all starts remain, row 1 in the first block has
   the omitted successor, and that block and the full checker both
   reject. This is a bad certificate, without a violation claim.

Search, quoting and scheduling are untrusted. There is no proof that
every row is reachable, of the BFS order, or of the smallest possible
cover. This checks a source graph. It does not establish Rust execution,
effect-handler correspondence, #581 scope admission or #585 issuance.
The intended driver consumer is the source closure check for a finite
safety packet. The installed driver is unchanged.

## Cost on the 70-row counters fixture

One sequential run, Lean 4.37.0, one worker, 16 GiB guard. The two proof
processes use the same quoted values. Kernel time is the Lean profiler’s
cumulative `type checking` time for the named proof, including kernel
declaration checking. Wall time and peak RSS are per-process values from
`lane_lean.py` (`wall`, `peak_bytes`), excluding common imports' builds.

| Module | Kernel type checking | Timed proof command | Process wall | Peak RSS |
| --- | ---: | ---: | ---: | ---: |
| ChunkWhole | 7.87 s | 7.877 s | 8.29 s | 3,598 MiB |
| ChunkSplit | 12.4 s | 12.453 s | 13.05 s | 1,288 MiB |

Peak RSS fell 64.2% and kernel type checking took about 58% longer.
Proposal and count checking took 1.64 s wall and 745 MiB in the shared
`ChunkPilot` process. The rejection control took 2.40 s and 804 MiB.
These are observations on this fixture, without a bound on memory use
for larger covers. The complete list stays resident and membership is
linear.

The planner charges 8 plus the number of distinct successors per row
against a target of 112. It produced widths 8, 8, 9, 10, 10, 10, 11 and
4. The diagnostic counted 260 deduplicated edges, 150 crossing blocks.
These counts describe the source successor relation, which can collapse
multiple action outcomes into one edge.

## 625-state preflight and next dependency

`ChunkProbe` is an executable diagnostic outside the proofs. At effects
revision `4aed37b03`, `twoCounters` and `initOrder` (both selection
`m`) each yield one start, 625 proposed states and 3,125 deduplicated
edges with fuel 4,096. Both return `checkSafe = false`. At the **first
start**, `diagnose` returns the gap `bounded table key`. In
[`SemSystem.typeBound`](https://github.com/vrai-lang/vrai/blob/4aed37b034d184d691723fc284d95d122cd454aa/formal/experimental/semantics/SemSystem.lean#L135-L142)
the key of `cells : Map<Node, any Counter>` resolves through
`type Node = 0..2`. The generated type check stops there. The same
probe accepts `countersPilot.good` and rejects `countersPilot.swapped`.

This gap precedes certification regardless of block size. No 625-state
kernel timing is available. Resume that measurement when the independent
semantics owner supplies reviewed support for the bounded key and its
generated obligations. Dropping the generated check would change the
guarantee.

## Reproduction

In `formal/experimental/chunks`, use
`just experimental-source-chunks RUNNER OUT`. RUNNER is the absolute
path to the fleet’s `delivery-v2/lane_lean.py`. OUT must be a fresh
absolute path under `/private/tmp`. The effects commit must be present in
the local Git object database. The recipe stages its sources by full
object ID, copies Surface syntax and JSON from this checkout, runs the
independence firewall and its self-tests, then checks 19 modules
sequentially in the fresh directory. The last module prints the
preflight. The measured run used the stage recipe and the same guarded
module commands individually. All 19 exited zero. The eight printed
axiom reports used only `propext`, `Classical.choice` and `Quot.sound`
or no axioms. The Lean audit rejects any other dependency on the
acceptance proofs and the omission control.
