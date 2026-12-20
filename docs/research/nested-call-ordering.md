# Nested action calls: which problem is reported first

**Status: Rust side measured, Lean side predicted and not yet run.** A caller that
binds a callee's result (`let t = self.callee();`) meets the callee's later faults
in a different order in the Rust engine and in the Lean IR evaluator. Every
fixture fails in both, so no passing check and no certificate depends on it. What
differs is which problem is reported first. Source inspection only said this;
the Rust column below is measured, the Lean column is a prediction until
`lean_compare.py` runs.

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

## Predicted Lean results (not measured)

From `collect` and `stepD`, for the start state of each fixture: an error at the
callee's fault (overflow) for every fixture with E2, with no successors listed;
division by zero for `no_callee_fault`; successors `[0, 0]` for
`invariant_no_callee_fault` and `[11, 12]` / `[12, 11]` for the `order_*` pair.
Fixtures disagreeing with Rust on the first problem: `caller_fault_first`
(Rust E1, Lean E2) and `invariant_vs_callee_fault` (Rust invariant, Lean E2).

## Classification

**Diagnostic disagreement**, not missed successors, a certification refusal or an
incorrect certificate. Both evaluators reject every disagreeing fixture, so
safety verdicts agree. A certificate is issued only after a passing check, and no
fixture passes, so none can be issued for them. What this does not establish:
models where the callee fault is guarded by `enabled`, wrapped in a `Try`, or
excluded by a constraint were not tried, and RFD0004's first-problem wording
should say which of the two orders it means.

## Reproduce

```
cd docs/research/nested-call-ordering
python3 run_rust.py /path/to/spock          # compare with observed.tsv
python3 lean_compare.py /path/to/spock /path/to/repo /path/to/workdir   # needs lake
```
