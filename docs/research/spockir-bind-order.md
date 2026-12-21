# Ordered action calls in the Lean IR evaluator

CP12 progress for [#608](https://github.com/vrai-lang/vrai/issues/608), based on
`7631048d0`. Affects [F0018](../F0018-verified-pipeline-plan.md) and the IR
boundary of [F0019](../F0019-surface-semantics.md). Keep B0 frozen and retain containment
on the executed IR. The base predates the containment patch, so a differential
pass here cannot authorize any change in admission on the integration branch.

## Regression gate

`just spockir-bind-order` builds and imports the isolated test module on a
hosted runner. Its three target guards failed on the original evaluator
(`36991ee83` captures those diagnostics). All three now run directly.

In [BindOrder.lean](../../formal/SpockIR/SpockIR/BindOrder.lean), the input
is a struct with field `n = i64max`. The callee yields zero, then overflows
adding one to the input field. All three observations previously reported only
that overflow (`undefined: integer overflow: 9223372036854775808`).

| Observation | Required result |
| --- | --- |
| Exhaustive call with continuation `1 / t.n` | Division by zero wins before the later overflow |
| OPS-29 guard `enabled(wrap(self))`, where wrap adds zero | The guarded action yields the original state |
| Raw outcomes of wrap | Yield zero, then overflow |

Controls check the raw unbound callee, exhaustive loss of the prefix at the
**outer** error boundary, a stopped continuation, fault before success,
empty choice and ordered duplicate yields. Additional guards distinguish the
two observers, exercise filtering and repeated blocks, and vary recursive
function fuel independently of nesting budget. These are Lean IR observations.
They do not test frontend lowering or certify the Rust binary.

Two fixture theorems check more than the rendered observations.
`ordered_blocks` proves equality of the raw event list, including both copies
of each yield and the final overflow with its caller state. It uses direct
reduction, independently of run membership. `yield_after_budget` reduces
budget 5 to exactly a budget error followed by a zero yield and proves that
the yield survives at **every** larger budget. At budget 7 the earlier error
has become an overflow. Across budgets the latter theorem promises successful
membership, while the ordered expansion theorem below holds at each budget.

## Ordered interface

In `formal/SpockIR/SpockIR/Eval.lean`, the new
`Sem.call : ActionId → List Val → Outs` receives `outsF n c fuel` directly
at both recursive construction sites (`outsF (n+1)` and `semAt n`).
Use `collect (S.call a vs)` only when asking for the entire callee result.
`outsF_succ`, zero-budget failure, arity checks, argument order and the
separate recursion fuel are unchanged.
The Rust compiler sends non-tail yields into the continuation
(`spock_engine/src/compile.rs`, `bind_action_ungated`, `Yield::Cont`).

`Prog.forward xs K` uses `Prog.oneOf` over events. A success chooses
`K v`, a fault chooses `Act.fail e` and an unlistable event chooses the same
limit error as `collect`. The `stepD .bind` clause lifts argument evaluation once,
then forwards the callee events to `K v := stepD S (env.put l v) k`.
`Prog.eval_forward` proves the following equality for **every** caller state `s`.

```lean
Act.eval 0 (Prog.forward xs K) s =
  xs.flatMap fun
    | some (.ok () v) => Act.eval 0 (K v) s
    | some (.err e _) => [some (.err e s)]
    | none => [some (.err (.limit "an action whose outcomes cannot be listed") s)]
```

The callee passes its yield through the local. Each continuation starts at
the caller state. `eval_stepD_bind` specializes the theorem to successful
arguments. Failed arguments give the single corresponding fault
(`eval_stepD_bind_args_error`). `none_not_mem_outsF` rules out unlistable events.
This is ordered list equality, including empty expansions, repeated values,
all continuation events and the unobserved suffix. Lean may compute a strict
list. The theorem makes no claim of lazy execution, memory bounds or absence
of Rust work after a short circuit.

* Ordinary `evalF .enabled` reads `firstOk` on the **continued** events. It
  skips empty expansions, stops at a yield or an earlier error and returns
  false on exhaustion. A successful prefix says nothing about suffix safety.
* `runAction` and full exploration use `collect`. The earliest continued
  error discards all partial successors. `collect_forward_ok` inverts clean collection
  to clean callee collection and clean continuations for every occurrence,
  with concatenated results, and proves the converse.

## Unsupported execution modes at CP12

Rust selects exhaustive enabledness in three cases
(`spock_engine/src/compile.rs:2334–2343,4897–4899`). None is covered by the
ordinary first-success comparison, including combinations of these cases.

| Rust selector | Boundary of the Lean result |
| --- | --- |
| Action ID belongs to a refinement's `exhaustive` list | Exhaustive spec checks remain unsupported. The lowerer supplies IDs for `init_to` and `next_any` (`spock_types/src/lower/refine.rs:91`). Lean `Syntax.Refinement` carries map, init, next and fairness without the separate exhaustive list. |
| Action index is at or above `exhaustive_from` | The live query threshold is a compiler input. The ordinary evaluator cannot reconstruct it from the action body. This includes generated nonvacuity queries where the threshold is set. |
| `permuted.is_some()` | Symmetry-reduced execution remains unsupported for certification by this repair. Lean `evalS .enabled` does exercise exhaustive `collectS` and rejects any fault. A successful `runActionS` agrees with `runAction` on the same input. Under renaming, `runActionS_rename` gives a permutation of renamed successes or failure on both sides under its hypotheses. Permutation alone cannot justify first success or identical fault order across renamings. |

Never infer the mode from synthesized action names. Retain containment.
Future comparisons need independently bound mode inputs and a matching
observer, or a proof that the observers agree on the inputs in question.

## Proof inventory at CP12

The focused gate has 24 guards and 21 axiom reports. It imports
`SpockIR.Equivariant`. One paired guard evaluates the same expression with
the same environment and budget. After a yield followed by overflow,
`evalF` returns true, `evalS` refuses with `symErr` and full collection
reports the exact overflow. On `36991ee83` only the first result differs,
with `evalF` reporting overflow too.

The exhaustive observer distinguishes a clean stopped continuation (disabled)
from a stopped continuation followed by a callee fault (refusal). It refuses
both orders of a success and a fault. Ordinary enabledness accepts the
success-first order and reports the error in the other order.

| Lean modules | What the repaired proofs use |
| --- | --- |
| `SpockIR.Den`, `BigStep` | `Steps.bind` and `bindCallErr` use individual events. `run_stepD_iff` characterizes run membership. The separate list equality above fixes order and multiplicity. |
| `SpockIR.Mono` | `outsF_ext` transports the prefix before a budget error and every successful event. Observer stability retains the non-budget premise. |
| `SpockIR.SymEval`, `SymAgree` | `Sem.ofS` exposes raw events. `PAg.forward` composes agreement on identical lists or carries through a symmetric failure, even if every successful continuation stops. |
| `SpockIR.Equivariant` | `PRel.forward` transports clean renamed permutations or a failing event on each side. Equivariance does not establish equality of the first faults. |
| `Discipline.Sound`, `Init` | Five operation cases and two constructor paths use `call_sem_yield` for a single success. The reverse proofs split on collection. `bind_collect_error` supplies a failing run and `bind_collected` handles the clean case. |
| `Pipeline.Lowering.SimS` | For exhaustive simulation, `noErr_forward` propagates the no-error premise to the callee. Only then does `simS_bind` use clean collection. |
| `Pipeline.Lowering.SimEn` | For first success, `firstOk_forward_yield` preserves the first observation of any event list through a local identity yield. `enS_bind` checks budget, arity and slot validity and uses that equality without a clean-suffix premise. The lowering theorem retains its tail-call restriction. |

**Budget obligation.** `OLe` alone relates `[budget, ok v]` to `[]`.
`OExt` also requires inclusion of every successful event from the smaller
budget. In a forwarded block, a success comes from a callee success and a
continuation success. The induction transports both. `call_sem_yield` applies
the one-budget increase and `mem_outs_iff` to recover a top-level callee run.
Equality of complete successful results still requires clean collection.

The downstream checks include `Cert`, `Discipline` and
`Pipeline.Lowering.Verdict`. The measured fixture comparison by observer and
mode and fresh integrated containment checks remain separate rollout gates.
The Lean ordering proof does not establish compiler correctness for Rust
gates, effect-specific commit points, fairness, guard coverage or refinement
instrumentation.
