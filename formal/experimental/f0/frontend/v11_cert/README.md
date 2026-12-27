# v1.1 proofs from the Rust engine's states and traces

`v11/` proves a model by searching it inside Lean. Here the Rust engine searches and Lean only
checks. Every root proves `SourceStatementV11.Claim`, the
one statement of v1.1: the model, the settings left out, the slots of its state constraints, the
refinements left open, and the outcome. Everything here is experimental.

24 models of `v11_cert_coverage.tsv` are proved and audited: 20 `safe` and 4 `violation`, 9 of them
full and 3 under state constraints. 14 of the 24 have the same outcome in the ledger of `v11/`, and
10 are only here: 2 full and 8 projected, 2 of those under constraints. The other 26 rows are
`deferred`, see Limits. The [merged ledger](../ledger/README.md) counts each model once.

| Method | Models | Largest | CPU seconds |
|---|---|---|---|
| engine trace | 4 full violations | `klotski`, 117 states | 5 to 32 |
| engine states | 19 safe, 5 full and 14 projected, 3 of these constrained | `dijkstra_mutex::three`, 90,882 states | 10 to 6,333 |
| engine states, loaded in pieces | `bcast_byz::no_bcast` (projected) | 45 states | 1,643 |

`quicksort::three_values` and `voting::three_ballots` have no costs in the ledger. Their proofs and
audits are complete, but the run was stopped during a later model, before it wrote its costs. Their
rows were taken from the files of the run.

## What is trusted

Lean's kernel, the v1.1 definitions in `v11/`, and nothing that proposes. Every hint below can be
wrong. A wrong one makes a proof fail and cannot make a false claim pass: the kernel recomputes
the loader, every successor and every predicate from the source graph.

| Hint | Made by | What the kernel checks instead |
|---|---|---|
| reachable states | `spock check --certificate` | the starts are in the table, and each state is clean and steps into it |
| slots of successors | `V11Hint`, one lookup for each successor | the state at the slot equals the successor |
| counterexample | `spock check --json` | it starts, each step is a step, all but the last state are clean, the last fails as named |
| slot 0 under constraints | `V11Hint` | the constraints stop this step, and its target breaks no invariant |
| cuts of the initial states | `V11Hint` | each piece is what `init` gives for its values, and the pieces meet end to end |
| places of trace steps | `V11Hint` | the successor at the place equals the next state |

The engine writes a state set only for a model that refines another one. `engine.py` therefore
runs it on a scratch copy in which the model refines a specification with one state. The copy
also drops the settings that the claim excludes, symmetry among them, and moves state constraints
into `init` and `next`, because the engine writes no states for a model that sets them. The proof reads the corpus
file, not the copy, and `expect` and the engine's verdict are never evidence.

## Modules

- `V11Fast`: closure by slot. A slot is a path in the tree of states, written as a number, so the
  kernel fetches one state and compares once. `Fast.safe` concludes `Safe`.
- `V11FastC`: the same within constraints. The table holds the admitted states. A slot is that of one
  step, from its source to its target: a place in the table, or slot 0, and then the kernel checks
  `outside`: the constraints stop the step, and the target is clean. So a target can have a place from
  one source and slot 0 from another, as a step constraint may ask. Steps and deadlock are judged on
  the raw model. `FastC.safe` concludes `SafeC`.
- `V11Slice`: names the tree piece by piece, proves contiguous slices in separate files, and
  joins them. Only `Covered.node` builds a larger claim, from two neighbours and the state between
  them, so a gap, an overlap or a wrong order does not typecheck. The plain table checks at
  most four states per reduction so the kernel can release its cache between subtrees.
- `V11Load`: `Bound` in pieces, for models whose `init` tries many choices. `loadR` is the term of
  the loader with a variable for its run of `init`, and equals the loader by definition. The run
  is then checked over consecutive values of the first choice. `Loads.bound` concludes `Bound`.
  `readCR`, `AroundC` and `Loads.boundC` do the same for `readC`, and keep the scope and the
  constraints. `AroundC` holds for every run of `init`. So it needs no initial state, and the
  context it is stated for may have any placeholder as its starts.
- `V11Span`: checks a trace in spans of consecutive steps that join only end to end. A trace may
  have no step. `replayed` concludes `Violation`. `replayedC` also checks that the constraints let the
  whole trace through, and concludes `ViolationC`.
- `V11StepFast`: step properties beside these closures. A table checked by slot covers every state within the
  constraints (`Fast.inside`, `FastC.inside`), so `Held` of `v11/V11StepCert` over the same table gives `SafeS`.
  `heldslice` proves it slice by slice, and only `Held.node` joins them. It also has the certificate of a
  failing step, which the older format cannot hold. The [CLI](../cli/TASKS_W11C.md) uses it. `prove.py` does not.
- `V11RefineFast`: the [CLI](../cli/TASKS_W12C.md) uses `refineslice` to share a single evaluation of
  `Program.look` per state between the closure, step properties and refinement maps. `Fast.Joint.covered` proves
  all three premises of the existing `safeR` rule. On an unconstrained table the slots prove that every
  target occurs in the table. `Covered.refines` uses the checks at those states to recover the target
  checks after joining the slices. Each edge still has to map to a stutter or a spec step.
  A constraint can exclude a successor from the table, so the full checks still run on those raw steps.
  Starts are checked separately.
- `V11TemporalFast`: temporal properties beside these closures. A table checked by slot has every reachable state
  (`Fast.reached`), and `eachslice` proves the checks of `v11/V11TemporalSplit` slice by slice.
  `temporalTable` names subtrees down to individual states. On an unconstrained mapped table
  with several slices, `alongslice` checks closure, fair paths and the first product together at each
  state. The join projects the closure and the paired checks separately. Further products use
  `eachslice` on the same table. The [CLI](../cli/TASKS_W14C.md) can then check transitions
  without repeating range and invariant checks.
  `Fast.each_steps` uses the closure proof on that same table to recover the checks with `legal.steps`.
  A loop witness may leave the table, so it still gets the full check.
- `V11Hint`: untrusted. Sorts the engine's states, finds slots and places, and cuts starts. It
  reads traces with `decodeValue` of `v11/V11Witness.lean`, and explores nothing.
- `V11FastAudit`: the audit of `v11/`, and in addition no dependence on `V11Hint` or `V11Search`.

There is one trace reader, `V11Witness`. `V11Hint` writes what it reads as a certificate, and
proof files read only the certificate. The audit refuses a root that imports either module.

## Running

```
just build BUILD LEAN
just controls BUILD OUT LEAN DUMP SPOCK
just prove BUILD OUT LEAN DUMP SPOCK
just prove-some BUILD OUT LEAN DUMP SPOCK sliding_puzzles::klotski
just ledger OUT ...
just pins
just manifest OUT
```

`models.tsv` lists the models and the method for each. The method `kept` marks a proof of Wave 9
over the cap below. `prove` does not run it, and `ledger` leaves its row as it is. At most 10 Lean processes run
at once, or `JOBS` if that is lower. In the ledger, `proved_s` is wall time from the engine's start to an accepted
theorem, `wall_s` adds the audit, and `cpu_s` is the CPU time of all Lean processes.

The ledger joins several runs, made while other work kept the machine at a load of 100 to 300 on 16
cores. So wall times are mostly waiting, and only `cpu_s` says what a proof costs.

## Limits

- **Closure state by state stops at 2,000 states, by choice.** Every state costs kernel time, so a
  larger model is hours of work and says nothing about the next one. Those belong to symbolic
  induction on v1.1 itself. The engine stops at 2,001 states, and `prove.py` counts again what the
  engine wrote. The 17 proofs over the cap, up to `dijkstra_mutex::three` with 90,882 states, were
  finished before it was set. They are kept, not run again.
- Rows with outcome `deferred` in the ledger are not proved here. [`v11_sym`](../v11_sym/README.md)
  has since proved five of these: `chameneos::four`, `simple_regular::eight` and all of `acp_sb` but
  `valid`. The state counts are the engine's:

  | Deferred to symbolic induction | States |
  |---|---|
  | `chameneos::four` (full) | 34,534 |
  | `stale_shrink::patient_waits_twice` (full) | 43,348 |
  | `readers_writers::three` (projected) | 21,527 |
  | `yo_yo_pruning::all_graphs` (projected) | 26,731 |
  | `binary_search::five_values` (projected) | 27,953 |
  | `barriers::six` (projected) | 29,279 |
  | `simplified_paxos::four_replicas` (projected) | 48,514 |
  | `elevator::liveness_large` (projected) | 50,653 |
  | `acp_sb::three_participants` (projected) | 54,944 |
  | `acp_sb::valid` (projected) | 54,944 |
  | `acp_sb::decision_reached_no_fault` (projected) | 54,944 |
  | `acp_sb::ac5` (projected) | 54,944 |
  | `sailfish::three_nodes` (full, constrained) | 109,604 |
  | `disruptor_mpmc::mpmc` (projected, constrained) | 112,929 |
  | `slush::small` (full) | 274,678 |
  | `simple_regular::eight` (full) | 277,726 |

  `chameneos::four` and `stale_shrink::patient_waits_twice`, both full, had proofs of the plain
  `Safe` statement here before every root became a `Claim`. They were not proved again, so they do
  not count. The method still covers them, at about 1,400 and 2,100 CPU seconds.
- `vote_proof::three_acceptors` (projected, 6,962 states) is deferred too. Its last run was cut off at 260 of 512 slices, to move on to symbolic induction. An earlier run,
  itself interrupted, had finished its proof and audit, but it is not counted here.
- 9 more models are deferred only because `v11/` already proves them:
  `voucher_transaction::transfer`, `voucher_transaction::redeem`, `paxos::three_acceptors`,
  `ddmin::ddmin_protocol`, `majority::three_values`, `single_lane_bridge::two_each_way`,
  `span_tree_test::four_nodes`, `elevator::safety_small`, `elevator::liveness_medium`. They had
  proofs here before every root became a `Claim`, and were not run again.
- Models with more states than those in the table were counted and not tried. By the engine's count,
  `lamport_mutex::three_procs` has 724,274 and `ewd998::small` 1,520,618; `boulanger::three_procs`
  and `checkpoint_coordination::three` were stopped at 4 million. `bakery::two_procs` has 655,200
  initial states.
- Under constraints a trace counts only if they let every state of it through, the last one included.
  The engine can end its trace in a state that they exclude, and then `V11Hint` refuses the trace.
- No model here has `step_constraints`. `controls.py` tests the slots and traces of such models on
  contexts that it makes with the loader.
- `V11Load` needs an `init` that comes to a choice before any guard or branch.
- The cost is evaluation, about 0.02 to 0.5 CPU seconds a state. Slots remove the lookup and do
  not make the evaluator faster.
- Every corpus trace proved here ends in a broken invariant. The check also takes deadlocks, which one
  control exercises, and faults, which none does.
- `expect`, liveness, step properties and refinement are outside `Safe`, as in `v11/`. `SafeS` covers step
  properties, and no row of this ledger is one.
