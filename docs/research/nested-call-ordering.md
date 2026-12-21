# Nested action calls: which problem is reported first

**Status: Rust side measured, Lean side predicted and not yet run.** A caller that
binds a callee's result (`let t = self.callee();`) meets the callee's later faults
in a different order in the Rust engine and in the Lean IR evaluator. In two
fixtures this changes the observable outcome category (Rust reports an invariant
violation where the IR evaluator reports an evaluation error). In three more it
changes only which fault, or how many successors, are reported. Source
inspection suggested this; the Rust column below is measured, the Lean column is a
prediction until `lean_compare.py` runs.

## Where the order comes from

* Lean: `SpockIR.stepD` on `.bind` (`formal/SpockIR/SpockIR/Eval.lean:470-474`)
  calls `S.call`, which is `collect` over the callee's complete outcomes
  (`Eval.lean:424-429`, `708-710`). The first callee error is the answer, so the
  continuation never runs on yields that precede it.
* Rust: `bind_action_ungated` (`spock/crates/spock_engine/src/compile.rs:1886`)
  compiles the callee with `Yield::Cont` (`compile.rs:2070`). Each callee yield
  stores the value and executes `Inst::Call` into the continuation
  (`compile.rs:2294-2298`, `vm.rs:1144-1151`). The continuation, and any state it
  emits, runs before the callee's next arm.

## Lowering does not remove the case

`spock check --ir-json` shows the caller as `Bind { local, action, args, then }`
over a callee whose body is `Any [Yield .., Yield ..]`. The `Bind` survives to
the engine, and `bind_action_ungated` is the only path that compiles a non-inlined,
non-tail bind. The one exception is a tail call (`then` yields the bound local
directly), which is compiled in place; the fixtures bind and then use the result,
so they are not tail calls.

## Fixtures and Rust results

All fixtures: `S { n: Int }`, `init` is `n = MAX` (the `order_*` pair starts at 0),
`callee` is `any { A, B }`, `next` binds `let t = self.callee();`. `E2` is the
callee arm `self.n + 1` (integer overflow at MAX). `E1` is the caller's
`1 / t.n` with `t.n = 0` (division by zero). Recorded in
[observed.tsv](nested-call-ordering/observed.tsv) by
[run_rust.py](nested-call-ordering/run_rust.py) on the CLI built from this tree.

| Fixture | Callee arms | Caller | Rust first problem | Site | Trace | generated |
|---|---|---|---|---|---|---|
| caller_fault_first | A=0, E2 | `1 / t.n` | division by zero (E1) | line 9 | init | 1 |
| reversed_arms | E2, A=0 | `1 / t.n` | overflow (E2) | line 5 | init | 1 |
| no_callee_fault | 0, 0 | `1 / t.n` | division by zero (E1) | line 9 | init | 1 |
| no_caller_fault | A=0, E2 | `t` | overflow (E2) | line 5 | init | 2 |
| invariant_vs_callee_fault | A=0, E2 | `t`, invariant `n > 0` | invariant violated at n=0 | none | init, callee:0 | 2 |
| invariant_reversed_arms | E2, A=0 | `t`, invariant `n > 0` | overflow (E2) | line 5 | init | 1 |
| invariant_no_callee_fault | 0, 0 | `t`, invariant `n > 0` | invariant violated at n=0 | none | init, callee:0 | 2 |
| enabled_guard_only | A=0, E2 | `self`, guarded by `enabled` | ok | none | none | 2 |
| order_ab / order_ba | 1,2 / 2,1 | `t.n + 10`, invariant `n < 11` | invariant violated at 11 / 12 | none | first callee yield | 2 |

`caller_fault_first` and `invariant_vs_callee_fault` are the separating cases.
Both contain a callee fault (E2) that the Lean evaluator reaches before anything
the continuation does. Rust reports E1 in the first, and the continuation's
invariant violation in the second, because arm 1's continuation runs before arm 2.
The reversed-arm controls report E2 in Rust as well, and the fault-removed controls
have no E2 to disagree about. `no_caller_fault` shows the other visible effect: Rust
has already emitted the first callee yield (`generated` 2) when it reports E2.
`order_ab` and `order_ba` show that successor order follows the callee's arm order
through the continuation.

## Variants

`enabled_guard_only` and `enabled_guard_reversed` guard `next` with
`require enabled(self.callee())`, which stops at the callee's first yield: Rust and
Lean both pass the first and both report E2 on the second.
`enabled_guard_then_bind` adds the bind after the guard and behaves like
`caller_fault_first`. `constraint_excluded` and `constraint_excluded_invariant`
use `constraints = [S::positive]`, which excludes the first yield (n=0); Rust still
runs its continuation and checks the invariant on it before arm 2, as
[any-error-semantics](any-error-semantics.md) found. A `Try` region cannot be
written in a model (`Builtin::Defined` is only wrapped around `--cover` goals,
RFD0004), so no fixture exists for it.

## Predicted Lean results (not measured)

From `collect`, `firstOk` and `stepD`: the callee's first fault for every fixture that
has one, with no successors listed; division by zero for `no_callee_fault`;
successors `[0, 0]` for `invariant_no_callee_fault`, `[11, 12]` / `[12, 11]` for the
`order_*` pair, and `[self]` for `enabled_guard_only`.

## Classification

An invariant violation against an evaluation error is an observable outcome
disagreement even when neither run calls the model safe. A diagnostic
disagreement keeps the outcome category and differs in the fault, trace or
successors emitted before it.

| Fixture | Predicted classification |
|---|---|
| invariant_vs_callee_fault | outcome (Rust invariant, Lean error E2) |
| constraint_excluded_invariant | outcome (Rust invariant, Lean error E2) |
| caller_fault_first | diagnostic (Rust E1, Lean E2) |
| enabled_guard_then_bind | diagnostic (Rust E1, Lean E2) |
| no_caller_fault | diagnostic (both E2; Rust emitted 1 successor first, Lean 0) |
| constraint_excluded | diagnostic (both E2; Rust emitted 1 successor first, Lean 0) |
| the other eight | none predicted |

Whether any of these is a missed successor, a certification refusal or an incorrect
certificate is a separate question, answered by the certification probe below:
no certificate exists for a failing check.

## Certification probe

`cert/` holds three fixtures with a trivial abstract spec and
`refines = [cert_spec::main via S::as_spec]`. Measured with `spock check
--certificate`: `enabled_guard_only` (admitted) issues a certificate (1 state, 0
steps); `caller_fault_first` (exit 150) and `invariant_vs_callee_fault` (exit 12)
issue none. `lean_compare.py` also runs `spockworld` on the issued certificate and
fails if a certificate is issued for a failing check. The `spockworld` result is
not yet measured.

## Reading Lean's ordered events

`lean_compare.py` used to read the `spockir walks` answer, `Ctx.successors`, which is
`collect` over the outcomes: once any outcome is an error it lists no successors, so the
comparison saw `emitted = 0` and no invariant check before every fault, even where Lean's
own outcome list yields a state first. It now replays the search over the ordered outcomes
(`SpockIR.outs` of the action's program, written by
[NestedEvents.lean](../../formal/SpockIR/NestedEvents.lean)), the way
[any-error](any-error-semantics.md)'s `agreement.py` does: invariants then constraints on
each yielded state, the first fault or violation is the answer.

Two flat controls from any-error, `poszx` and `zx` (`any { S { n: 0 }, S { n: self.n + 1 } }`
with no bind, Lean outcomes `[0, overflow]` at MAX), must agree with Rust on the events.
`check` also replays every fixture over the walks answer and fails if either control agrees
there, so it shows the reading it replaced is the one that splits them. Fed the walks
answer for `[0, overflow]`, the `lean_result` of ed1995033 gives zx `DIAGNOSTIC` (emitted 0
against Rust's 1) and poszx `OUTCOME` (error against Rust's invariant). The event replay
agrees on both (`just test`, on the same documents).

The nested fixtures are a different case. `stepD .bind` lifts the continuation over the
collected callee, so a callee fault stops the caller's program before its continuation runs
on any earlier callee yield. The caller's ordered outcomes then hold the fault alone, for
example `[overflow]` for `no_caller_fault`. The event reading should therefore keep all six
predicted disagreements, including `no_caller_fault`, `constraint_excluded` and the two
OUTCOME cases. That is the bind gap, not the harness. The exported IR of all four keeps
`next` as a `Bind`, and zx and poszx have none. This is predicted from that IR and
`Eval.lean`, and has not been measured: `just compare` needs `lake env lean --run`, which runs host-side.

## Reproduce

```
cd docs/research/nested-call-ordering
just rust /path/to/spock      # compare with observed.tsv (14 fixtures, then the 2 controls)
just test                     # the event replay on fixed documents, python3 only
just compare /path/to/spock   # needs lake; exits 1 on any Rust/Lean disagreement
just cert /path/to/spock      # needs lake; the certification probe
```
