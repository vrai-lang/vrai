# v1.1 proofs from the Rust engine's states and traces

`v11/` proves a model by searching it inside Lean, and its search stops at 4,200 states. Here
the Rust engine searches and Lean only checks. The statements are those of `v11/`: `Safe` and
`Violation` of `V11System`, about the corpus source, with the scope as part of the claim. This
directory changes nothing in `v11/`. Everything here is experimental.

26 models of `v11_cert_coverage.tsv` are proved and audited: 22 `Safe` and 4 `Violation`. 18 of
them have the same outcome in the ledger of `v11/`, which holds 148. The other 8 are new, 4 of
them full. So the two ledgers together hold 156 of 294 outcomes, 48 of them full, and each model
counts once (`just count`).

| Method | Models | Largest | Cost |
|---|---|---|---|
| engine trace | 4 full violations | `klotski`, 117 states | 2.4 to 4.0 s wall, each run alone |
| engine states | 20 safe, 8 full and 12 projected | `patient_waits_twice`, 43,348 states | 100 to 3,392 CPU seconds |
| v1.0.1 symbolic proof | `simple::five` (full), `real_time_hour_clock::mc` | 723 states | 8.5 and 7.7 s wall, each run alone |

The search in `v11/` proves the last two as well, at 372 and 61 seconds of Lean time before the
lanes were joined.

## What is trusted

Lean's kernel, the v1.1 definitions in `v11/`, and nothing that proposes. Every hint below can be
wrong. A wrong one makes a proof fail and cannot make a false claim pass: the kernel recomputes
the loader, every successor and every predicate from the source graph.

| Hint | Made by | What the kernel checks instead |
|---|---|---|
| reachable states | `spock check --certificate` | the starts are in the table, and each state is clean and steps into it |
| slots of successors | `V11Hint`, one lookup for each successor | the state at the slot equals the successor |
| counterexample | `spock check --json` | it starts, each step is a step, all but the last state are clean, the last fails as named |
| places of trace steps | `V11Span` | the successor at the place equals the next state |
| rows and layout | `V11Induct`, `V11Hint` | the bridge equations of v1.0.1, and agreement at each row |

The engine writes a state set only for a model that refines another one. `engine.py` therefore
runs it on a scratch copy in which the model refines a specification with one state. The copy
also drops the settings that the claim excludes, symmetry among them. The proof reads the corpus
file, not the copy, and `expect` and the engine's verdict are never evidence.

## Modules

- `V11Fast`: closure by slot. A slot is a path in the tree of states, written as a number, so the
  kernel fetches one state and compares once. `Fast.safe` concludes `Safe`.
- `V11Slice`: names the tree piece by piece, proves contiguous slices in separate files, and
  joins them. Only `Covered.node` builds a larger claim, from two neighbours and the state between
  them, so a gap, an overlap or a wrong order does not typecheck. Each kernel theorem covers at
  most seven states, which keeps memory under 1 GB a process.
- `V11Span`: reads the engine's tagged states and its untagged traces, and checks a trace in
  spans of consecutive steps that join only end to end. `replayed` concludes `Violation`.
- `V11Induct`: `Induct.inductionSafe` proves `Safe` from any invariant of v1.1 values.
  `Induct.agrees` carries a v1.0.1 symbolic proof over through `V11Agree`.
- `V11Hint`: untrusted. Sorts the engine's states and finds slots. It explores nothing.
- `V11FastAudit`: the audit of `v11/`, and in addition no dependence on `V11Hint` or `V11Search`.

`v11/V11Witness.lean` is another trace reader, which the search in `v11/` uses. No proof here may
import it, and the audit of `v11/` refuses a root that does.

## The symbolic bridge

`simple::five` and `real_time_hour_clock::mc` have v1.0.1 proofs by the scatter and timer rules.
Those rules already show, for every row, what the v1.0 step does. `Steps` packages that fact, one
definition for each rule and none for a model, and `Induct.agrees` compares it with the v1.1 step
at each row. The v1.0 reader is not run once for each state, which is what made the certificates
in `v11/` slow.

The v1.0 half stays symbolic. The v1.1 half is still checked row by row, so the cost grows with
the number of states. A rule that covers all rows of v1.1 at once would need its own proof about
the v1.1 evaluator, and none is attempted here.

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

`models.tsv` lists the models and the method for each. `JOBS` sets the number of Lean processes,
10 if unset. In the ledger, `proved_s` is wall time from the engine's start to an accepted
theorem, `wall_s` adds the audit, and `cpu_s` is the CPU time of all Lean processes.

The ledger joins several runs. The traces and the symbolic models ran one at a time. The others
shared a run with up to 13 more, so their wall times are mostly waiting and only `cpu_s` says
what they cost. Wall times also depend on the rest of the machine: at a load of 120 on 16 cores
`klotski` took 6.7 s and `simple::five` 18.0 s.

All 26 rows were measured before `v11/` learned state constraints, characters, strings and floats.
Eleven were proved again after that, with the same outcome, scope and states: the 8 new ones,
`tie_break_cascade` and the two symbolic ones. The other 15 were not run again here. `v11/` proves
those itself, with the same outcomes.

## Limits

- The 44 other models that `v11/` loads without an outcome have none here either, 10 of them
  full. They were not attempted. Most have over ten thousand states, and the export stops at
  60,000. A few are smaller, such as `braf` with 6,376, and should be within reach.
- Models with state constraints take no part. `Bound` loads through `read`, which refuses them;
  `v11/` proves them through `readC`.
- The cost is evaluation, about 0.02 to 0.5 CPU seconds a state. Slots remove the lookup and do
  not make the evaluator faster.
- A trace needs an invariant or deadlock report. Step faults and faulting predicates are refused.
- A symbolic rule takes part only if its rows are integers and tables of integers or bare
  constructors, and if v1.0.1 has the rule.
- `expect`, liveness, step properties and refinement are outside `Safe`, as in `v11/`.
