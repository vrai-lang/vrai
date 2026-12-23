# Symbolic induction on v1.1

Safety by an inductive invariant over symbolic states. No state is listed, and neither is any start.
The claims are those of `SourceStatementV11`. Everything here is on the proof side: `V11Core` and the
statement do not change, and the audit refuses a root that falls back on a state set.

`SymHint` proposes a certificate for each model of `targets.tsv` and `prove.py` has the kernel check it.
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

## Limits

- A model with `step_constraints` has no symbolic proof here. A landing would have to show a predicate of
  two states, and there is no rule for that.
- An operator without a rule of its own is evaluated only on known arguments. Elsewhere `sev` asks
  for a split or is stuck, and then the proof fails.
- The checks are sound and not complete. A control that ends in `false` shows that this certificate
  is refused, not that no other one exists.
- `cache_build.py` and `cli/check.py` do not know these modules. They belong to other lanes.

## Commands

`just build`, then `just toy`, `just controls` and `just prove`. The justfile says what each takes. The toy model is
`controls/relay.spock`, and its certificate `controls/Relay.lean`. The same certificate, up to one
number, proves the model with a limit of 10 and of 1,000,000.
