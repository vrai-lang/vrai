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
[`SemSystem.lean:141`](https://github.com/vrai-lang/vrai/blob/4aed37b034d184d691723fc284d95d122cd454aa/formal/experimental/semantics/SemSystem.lean#L141)
`typeBound` checks the key before the value of `cells : Map<Node, any Counter>`.
It follows the alias `type Node = 0..2` at line 152. The range case
at line 137 returns true, so line 141 returns a gap. `generated`
(line 239) propagates it through the predicate slots to `diagnose`
(lines 290–291). This is a refusal before any closure proof, even
though the step relation can generate successors. The same probe
accepts `countersPilot.good` and rejects `countersPilot.swapped`.

Both unchanged `keyed_log` models hit that same branch at the first
start. Their `seen : Map<Node, Int>` already suffices, before
`logs : Map<Node, any Log>`. The 103-row `mem` and 83-row `tail`
explorations in the effects pilot therefore cannot supply a larger
positive using this pin.

This gap precedes certification regardless of block size. No 625-state
kernel timing is available. Resume that measurement when the independent
semantics owner supplies reviewed support for the bounded key and its
generated obligations. Dropping the generated check would change the
guarantee.

## Additional measurement while checkpoints 7–12 wait

### Selection screen

At `4aed37b03` the largest passing **unchanged** cover found was
`counters_pilot.good` (70). The screen first required a ready load and
a clean first start, then evaluated the original `checkSafe` on
`reach` with fuel 640. A passing result checks every start. A negative
screen alone cannot distinguish insufficient fuel from a violation.
These are executable observations over the following inputs, without
a claim about the largest possible instance of the language.

| Pinned inputs | Selections | Clean first start | Passing covers | Largest passing cover |
| --- | ---: | ---: | ---: | --- |
| `spock/specs` and `spock/examples` | 294 | 7 | 5 | `tcommit.three_rms`, 34 |
| `spock/bench/{contracts,effects,lang,traits}` and `formal/experimental/{scope,semantics,f0029}/fixtures` | 235 | 65 | 42 | `counters_pilot.good`, 70 |

Of 277 files, `examples/effects/ring_spec.spock` has no selections.
The modernized `allocator_implementation.spock` and `paxos.spock` did
not export because their relative imports `scheduling_allocator` and
`voting` are missing in that directory. They receive no credit.

### Larger counters instance

For a paired measurement above 70 I made one change in a scratch copy
of the pilot. The `good` model binds `type Node = {a, b, c};` instead
of `{a, b}`. The handler, actions, three invariants, deadlock setting,
`swapped` model, source semantics, chunk planner and proof rules are
unchanged. This is a scaling test, separate from the unchanged corpus.
The exporter produced a graph accepted by the pinned source semantics.
The kernel proves safety, the mandatory checks at every reachable state,
and 168 distinct cover rows. Both proof processes import the same
`ScaleCover`, which quotes one proposal with fuel 1,024. Neither proof
imports the other or the survey.

The planner at budget 112 produced 20 blocks. The diagnostic counted
819 distinct successor edges including 489 crossing blocks. The following
numbers use the same time and RSS definitions as the 70-row run.

| Module | Kernel type checking | Timed proof command | Process wall | Peak RSS |
| --- | ---: | ---: | ---: | ---: |
| ScaleWhole | 25.1 s | 25.136 s | 25.65 s | 10,509 MiB |
| ScaleSplit | 42.1 s | 42.247 s | 42.78 s | 1,495 MiB |

In this fresh build the closure process used 85.8% less peak RSS with
chunks and spent about 68% longer in kernel type checking. Shared
proposal, count and distinctness checking in `ScaleCover` took 5.86 s
wall with a 2,062 MiB peak. Counting that process, the largest
per-process RSS on the chunked route fell 80.4% from the whole route.

Times varied between runs. Before moving the distinctness proof into
the shared cover module, the whole and split checks took 32.5 s and
59.0 s of kernel type checking at 10,510 and 1,495 MiB respectively.
The 336- and 600-row proposals from four and five atoms passed an
executable preflight only. Given the 168-row whole check’s memory
cost, I stopped the paired run there under the 16 GiB guard. Neither
larger proposal is a kernel verdict or evidence for the bounded-key
models.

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

To reproduce the extra measurement in the same directory use
`just experimental-source-scale RUNNER EXPORTER OUT` with a new OUT
and an absolute path to `surface_ast_dump`. The recipe writes the
selection screen to `survey.tsv` and stages the derived source and
its raw graph in OUT. It prints the following SHA-256 digests for
comparison with this run.

| Artifact | SHA-256 |
| --- | --- |
| Exporter | `6e66828b4194e594a87790b4a4dd31b22ffbe6fbeb2d25e1c34b998d529fac34` |
| `counters3.spock` | `427420e92478ca6296164098c18c1fc346415f7f11ba8dafc36ea8d43879ad12` |
| `scaled.json` | `f96ae86a16d97141d90ece259e113bc336b87a9540203957f1f6213690ea86bb` |

The sandbox denied the nested recipe access to the guard’s slot file
before the first Lean command could start. I ran the identical module
commands directly through the same `lane_lean.py` in the recipe’s
freshly staged directory. All 17 exited zero. The firewall and its
self-tests passed. All seven printed axiom reports used only standard
axioms or none. The 529 sorted survey rows matched the initial screen.
Only the exporter was used from the installation. This measurement
does not exercise the installed certification driver or Rust search.
