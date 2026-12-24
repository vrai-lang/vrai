# Symbolic induction on v1.1

Safety by an inductive invariant over symbolic states. No state is listed, and neither is any start.
The claims are those of `SourceStatementV11`. Everything here is on the proof side: `V11Core` and the
statement do not change, and the audit refuses a root that falls back on a state set.

`SymHint` proposes a certificate for each model of `targets.tsv` and `prove.py` has the kernel check it.
`results.tsv` is what the last full run said.
The toy model in `controls/` has a certificate written by hand.

| Module | What it has |
|---|---|
| `SymValue` | Terms over cells, cubes (a domain for each cell, and linear facts), new cells |
| `SymLinear` | Linear forms, bounds with overflow, `entails_sound`, `farkas` |
| `SymEval` | `sev`, which follows `interp` on terms and says which cell or bound it needs |
| `SymSound` | `sev_ok`, `sev_fault`, and `eval_mono`, `run_mono` for more fuel |
| `SymTotal` | The two tables, hypotheses, case splits (`open_sound`), `Total` (`total_sound`) |
| `SymFrame` | `frame_sound`, and why a predicate holds of a term (`why_sound`) |
| `SymCert` | The checker of actions, `check_sound`, `maps_cells` |
| `SymStart` | `Hint.Inv`, `Enters`, `init_sound`, `contextStub%` |
| `SymInduct` | `stepCheck`, `inductionC`, `Sym.safe` |
| `SymHint` | Untrusted. Finds a certificate and writes it as JSON. No proof may import it |
| `SymRead` | `sym%`, which reads that JSON back as a term |
| `SymAudit` | `auditSym`: `auditRoot`, no hints, no state sets, and the theorems a root must use |

## What a reviewer should look at

- `Sym.safe` is the only way from here to a claim. Its certificate arguments are untrusted.
- `tables` binds the table `.model` to the program under proof and `.hint` to the hint's own. A
  hypothesis is reused only for the same table, function and argument, at no more fuel (`Hyp.says`).
- A hypothesis is the invariant or a constraint on the *source* state, or a guard that this branch has
  passed. `init` starts with none. The checker hands them down a branch, never up or across.
- `Total` proves that a term gives a Boolean, or a given Boolean. `Why.parts` uses the second to prove a
  predicate conjunct by conjunct. `know` takes one branch only after it has proved the condition.
- In `Total` a condition that failed is recorded as itself with the value `false`, at the fuel of the
  parts, not as a negation.
- `Enters` and `inductionC` are about `Context.lets`, so about both kinds of constraint. `startCheck`
  and `stepCheck` refuse a context with a step constraint, and `lands_sound` needs that there is none.

- A certificate may have holes, in two levels: groups, and the parts of a group. `filled` checks a range of
  both and only looks the others up. `filled_sound` needs all of them, and `startCheck_of` and
  `stepCheck_of` ask for ranges that cover everything. Every piece is a theorem of its own, because the
  kernel's memory grows with what one process has checked.
- What the source state owes (range, invariants, no deadlock) is a run as well: `owns`, for the action that
  returns the state.
- `Why.full` puts the cells of a landing into a `same` that lists none. It is applied before the check, so
  soundness does not depend on it.
- `begun` is the result about the starts alone: they are those of the source, there is one, and each
  enters the invariant or is excluded.

## Hints

A row of `targets.tsv` names the entry, text of this lane that is added to it (`models/`), the model, what the
claim leaves out, the constraints, the number of states where an engine counted them, and a model of
`hints/` whose invariants are the hint. The graph that a claim is about comes from the entry and `models/` only.

A hint costs least when it is a conjunction of small clauses, because a case then cites one of them. In
`ewd998` Safra's invariant is one clause for each place of the token. That took `small` from 506 CPU
seconds to 64. Options: `span` is the longest range whose values are listed, and `piece` the weight of one
theorem. `each` is the number of theorems in a process.

## What the claims say

- `acp_sb`: Projected, and thin. The models have no invariants, so the claim is that no reachable state faults.
  The temporal properties are left out.
- `ewd998`: Projected, within the state constraint. Liveness and the refinement are left out or pending. The 219
  million states of `four` are the figure in the notes of the spec, not a count of ours. Nobody counted those of `five`.
- `chameneos`, `simple_regular`, `bakery`: Full.
- `stock_ledger::large` and `simple::eight` are not in the corpus. Their models are in `models/`.

## Open

`open.tsv` has two models with a certificate that costs too much. The limit is 30 CPU minutes for a target
and 2 GB for a process.

| Model | What is known |
|---|---|
| `boulanger::three_procs` | The writer finds a certificate with `strengthening` added to `iinv`, so the invariant seems to be inductive. No theorem says so. There are 897 landings, 792 of them after `W2`. A sample projects 1,738 CPU s for the 882 that are kept, and the search took 290 s. That is over the limit without the source state, the 9 excluded successors and the 120 frames. Pieces of all three passed 2 GB as they were cut |
| `ewd998::six` | Certificate found. A sample projects 2,173 CPU s, with 143 s of that for the search |

## Limits

- A model with `step_constraints` has no symbolic proof here. A landing would have to show a predicate of
  two states, and there is no rule for that.
- An operator without a rule of its own is evaluated only on known arguments. Elsewhere `sev` asks
  for a split or is stuck, and then the proof fails.
- The checks are sound and not complete. A control that ends in `false` shows that this certificate
  is refused, not that no other one exists.
- `cache_build.py` and `cli/check.py` do not know these modules. They belong to other lanes.

## Commands

`just build` and `just native`, then `just toy`, `just controls`, `just weak` and `just prove`. The justfile says what
each takes. The toy model is
`controls/relay.spock`, and its certificate `controls/Relay.lean`. The same certificate, up to one
number, proves the model with a limit of 10 and of 1,000,000.
