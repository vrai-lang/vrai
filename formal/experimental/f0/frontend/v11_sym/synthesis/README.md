# Strengthening from counterexamples to induction

An invariant that a model declares is often true but not inductive. `v11_sym` then needs a hint: more predicates, written by hand.
This directory looks for them. Everything here is **untrusted**. The result of a search is an ordinary hint, and it counts only if
the unchanged `../prove.py` and `../SymAudit.lean` accept it. No candidate, solver or sample appears in a proof.

This is not a complete IC3. It has a small language of clauses, limits on everything, and no fallback when it fails.

## Outcomes

| Outcome | Meaning |
|---|---|
| `safe` | The kernel accepted the certificate, and the audit printed the standard axioms, `HINTS result: 0/0` and `closures 0` |
| `violation` | A run from an admitted start to a failed check of the original model. `violationC` replays it in the kernel |
| `open` | Everything else, with a kind: `timeout`, `unsupported`, `no-witness`, `language`, `start`, `budget`, `replay`, `excluded` |

A counterexample to induction (CTI) says that a step leaves the invariant. It does not say that a run gets there, so it never
refutes a model. A report without a state (`cti: null`) may come from an unsupported rule, a limit, or a search that found nothing.
It ends the attempt as `open` and teaches nothing.

## The loop

1. **Start.** Frame 0 is `init`. `probe reach` lists up to 2,000 reachable states: breadth first, then random walks from the seed.
2. **Ask.** The unchanged writer (`symhint`) tries the declared invariants and the clauses so far. Its failure report gives a CTI.
3. **Go back.** The state of the CTI becomes an obligation. If a step from the frame before leads to it, the state before it becomes
   an obligation one level earlier. If this ends in a reachable state, the run is real. It then refutes the model, or it kills each
   clause that it contradicts.
4. **Block.** Otherwise the state becomes a cube of literals over typed fields, map entries, bounds and set membership. Literals are
   dropped while the clause holds at the starts, holds in every known state, and is preserved relative to its frame. Elements of
   symmetric types become variables. At level one, when the sample covers the starts and their successors, a clause that
   holds on the sample goes directly into frame one. Moving it further still requires checking preservation.
5. **Push.** A clause moves up a frame when it is preserved there. A frame that the writer closes is the proposal.

If the writer reaches its limit first, `probe nearby` and `probe alive` look for CTIs instead: single steps from states next to known
ones, and the deadlock question alone. When these find nothing, the clauses go to the final replay **without** a certificate. That is
no claim that they are inductive.

| File | What |
|---|---|
| `synth.py` | The loop, the final replay and the receipts |
| `language.py` | Literals, clauses, renamings, and the sample of reachable states |
| `limits.py` | CPU and memory budgets, and the watch over child processes |
| `Probe.lean` | Native questions: reachable states, relative induction, nearby failures, replay of a run |
| `controls.py` | The controls below |
| `proposals/`, `receipts.tsv` | What the frozen generator proposed, and what came of it |

## Limits for each model

1 worker, 32 rounds, 128 clauses, 300 CPU s for discovery, 1,200 CPU s for the final writer, kernel and audit, and 2,000 MB for each
process. CPU time counts every child process. `final` sets two settings of `prove.py` for its own process: `JOBS=1`, and a longer wall
limit, since the CPU budget is the limit here. A receipt of a proof is never replaced by a later attempt without one.

## Results

Generator `61d113a128380b1b` (`af19e7929`), seed 1, all from `receipts.tsv`. The machine was busy, which also raises CPU time.

| Model | Role | Outcome | Rounds | Candidates | Killed | Clauses | Discovery | Final replay and audit |
|---|---|---|---|---|---|---|---|---|
| `voucher_transaction::cancel` | development | `safe` | 6 | 10 | 2 | 8 | 129.7 CPU s, 60 MB | 649.2 CPU s, 1,297 MB |
| `voucher_transaction::redeem` | development | `safe` | 6 | 10 | 2 | 8 | 129.6 CPU s, 60 MB | 649.6 CPU s, 1,298 MB |
| `voucher_transaction::transfer` | **holdout** | `safe` | 6 | 10 | 2 | 8 | 114.1 CPU s, 60 MB | 609.4 CPU s, 1,294 MB |
| `boulanger::three_procs` | development, over the cap | `open` | 4 | 3 | 0 | 3 | 227.9 CPU s, 63 MB | 588.0 CPU s, 45 MB |

Each `safe` audit prints `axioms [propext, Classical.choice, Quot.sound], legacy 0/0, search 0/0`, `HINTS result: 0/0` and
`SYMBOLIC result: closures 0`. In the voucher runs 25 more cubes were turned down because a step loses them. The `rejected` column
is 0 everywhere: it counts only clauses that a start or a known state refuses at admission.

Against the hand-written hint of the same base (`../results.tsv`, measured there on another day):

| Model | By hand | Proposed: replay | Proposed: with discovery | Predicates | Parts | Peak MB |
|---|---|---|---|---|---|---|
| `cancel` | 337.9 CPU s | 649.2 | 778.9 | 30, now 48 | 198, now 283 | 1,294, now 1,297 |
| `redeem` | 337.6 CPU s | 649.6 | 779.2 | 30, now 48 | 198, now 283 | 1,296, now 1,298 |
| `transfer` | 313.3 CPU s | 609.4 | 723.5 | 30, now 48 | 196, now 277 | 1,290, now 1,294 |

A proposal costs about twice as much to check as the hint that a person wrote.

### What the holdout shows, and what it does not

`transfer` was not run in any form before the generator was committed, and then once, unchanged. The proof is free of the template:
`synth.py` drops the `hint` column, and an audit hook refuses to open `templates/` and `hints/` during discovery. Two limits:

- **The author was not blind.** `templates/two_phase_commit.spock` was printed while this lane surveyed the code, before the design.
  The generator names no model and no predicate of it, but its literals could have been chosen with it in mind.
- **The models are close.** `transfer` has the `init`, `next` and invariants of `cancel` and other constants. All three proposals have
  the same 8 clauses. This shows that nothing was tuned for `transfer`. It says little about other protocols.

**The result depends on the seed.** After the holdout run, the same generator got five more seeds on `transfer`, for discovery only:

| Seed | 1 | 2 | 3 | 4 | 5 | 6 |
|---|---|---|---|---|---|---|
| Outcome | `safe` | proposed | `open`, budget | proposed | `open`, budget | proposed |
| Discovery, CPU s | 114.1 | 174.2 | 300.9 | 143.4 | 300.9 | 137.5 |

Seed 1 is the default and was the one used in development. The proposals of 2, 4 and 6 were not proved.

### `boulanger::three_procs`

It stays `open`. The declared invariants alone stop the writer at its limit, so the CTIs came from `nearby` and `alive`. They led to:

```
all i0 in 1..=3 { !(i0 in self.unchecked[i0]) }
all i0 in 1..=3 { self.max[i0] != 3 }
all i0 in 1..=3 { (self.flag[i0]) ==> self.pc[i0] in {Pc::E1, Pc::E2, Pc::E3, Pc::E4} }
```

The second is the ticket bound and the third the flag implication, so this is what `strengthening` in `../hints/boulanger.spock` says.
Each was preserved relative to its frame, and no state of the last frame is a deadlock, by the untrusted probe. The final writer then
ended after 588 CPU s of its 1,200. It names the first branch that it could not close: process 1 in `E2` takes the last process,
2, out of `unchecked`, while the ticket of 2 is 1. It found no state for it (`cti: null`), so this is `no-witness`: neither a failure
of induction nor a refutation. The branches after it were not looked at. The hand-written hint stops at the 1,800 s limit without naming a branch (`../README.md`).

## Known limits of the frozen generator

- **A null CTI ends the attempt.** `nearby` and `alive` take over only when the writer is stopped, not when it finishes without a
  witness. With the guard of the commit removed, samples of 100, 150 and 250 states end as `open` (`no-witness`), although 30 and
  2,000 states lead to the violation. `open` is a correct answer there, but a weak one.
- **It is not repeatable near a CPU limit.** From 60 states that model once became a `violation` and once stayed `open`: the writer
  needs about the 60 CPU s that it gets, so the load of the machine decided. No voucher run in the table reached a limit of the writer.
- Both were found after `transfer` had been run. To change the generator then would have spoiled the holdout, so it is as it was.
  A repair needs a new digest and another holdout.
- Clauses are single implications over the fields of the state. There are no sums, no quantifier alternation, and at most 5,000
  renamings of elements.

## Controls

`just controls` runs all of them: 49 checks, all passed with the frozen build.

| Group | Checks | What must not happen |
|---|---|---|
| `writer` | 4 | `../weak.py` (2 refused) and `../diagnose.py` (9 diagnoses) run unchanged, and each report gets the right kind |
| `refutes` | 8 | A provider that commits too early is a `violation`, by a run that the kernel replays. One of the two runs is found from a CTI through its predecessors |
| `silent` | 6 | A null CTI makes no clause, no reachable state and no refutation |
| `blockers` | 6 | A clause that a start breaks is refused, and forced in it dies. A run to a cube kills its clause, not the model |
| `stale` | 2 | A proposal for another graph does not reach the kernel |
| `corrupted` | 4 | A certificate without predicates, without a group of steps or with another start does not pass |
| `exhausted` | 10 | CPU, rounds, clauses, memory and the final CPU limit end as `open`, and the receipt of a proof keeps its bytes |
| `withheld` | 4 | Discovery cannot open a template or a hint |
| `finite` | 5 | No answer disagrees with the complete state lists of `tcp::two_peers` (1,182) and `voucher_transaction::cancel` (4,199) |

## To run it

```
just native BUILD TOOLS LEAN                      # BUILD is the library of ../justfile build
just synth BUILD OUT LEAN DUMP TOOLS voucher_transaction::transfer
just controls BUILD OUT LEAN DUMP TOOLS
just scope                                        # only files of this directory differ from d89657cd6
```
