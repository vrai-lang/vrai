# Ordered action calls in the Lean IR evaluator

CP8 progress for [#608](https://github.com/vrai-lang/vrai/issues/608), based on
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

## Unsupported execution modes at CP8

Rust selects exhaustive enabledness in three cases
(`spock_engine/src/compile.rs:2334–2343,4897–4899`). None is covered by the
ordinary first-success comparison, including combinations of these cases.

| Rust selector | Boundary of the Lean result |
| --- | --- |
| Action ID belongs to a refinement's `exhaustive` list | Exhaustive spec checks remain unsupported. The lowerer supplies IDs for `init_to` and `next_any` (`spock_types/src/lower/refine.rs:91`). Lean `Syntax.Refinement` carries map, init, next and fairness without the separate exhaustive list. |
| Action index is at or above `exhaustive_from` | The live query threshold is a compiler input. The ordinary evaluator cannot reconstruct it from the action body. This includes generated nonvacuity queries where the threshold is set. |
| `permuted.is_some()` | Symmetry-reduced execution remains unsupported for certification by this repair. Lean `evalS .enabled` does exercise exhaustive `collectS` and rejects any fault. The agreement and equivariance proofs still need migration. Permutation alone cannot justify first success or identical fault order across renamings. |

Never infer the mode from synthesized action names. Retain containment.
Future comparisons need independently bound mode inputs and a matching
observer, or a proof that the observers agree on the inputs in question.

## Proof inventory and sequencing

Paths below are relative to `formal/`. The first four rows concern
`SpockIR/SpockIR/`. At CP8 the first two rows compile, including
`outsF_ext` and `call_sem_yield`. `SymEval` also compiles with raw events.
The remaining proofs are pending. In particular `SymAgree.SemAg.call` still
expects the old monadic result. The focused gate does not import that proof.

| Files | Required bridge |
| --- | --- |
| `Den.lean`, `BigStep.lean` | Add image and run lemmas for forwarding. Change `img_stepD`, `Steps.bind`, `bindCallErr` and `res_stepD` to use individual event membership, handling `none` for abstract semantics. Keep `run_stepD_iff`. Recover `call_semAt_ok` and `run_stepD_bind` under explicit clean collection. Keep `runAction_ok/error` and `firstOk_outs`. Membership alone cannot prove order. |
| `Mono.lean` | Lift `SemLe.call`, `PLe`, `stepD_le` and `MonoAt.outs` to the stronger event relation below. Recover budget stability of both observers, `call_sem_ok/error`, `run_stepD_bind_actionProg` and `enabled_actionProg`. Preserve the non-budget premise. |
| `SymEval.lean`, `SymAgree.lean` | Feed raw `outsS` through `Sem.ofS`. Lift `SemAg.call` to `OAg`. For equal inputs use `OAg.flatMap` with related continuations. Otherwise transport the symmetric error witness through forwarding. Update `stepD_ag`, `semS_ag` and the mutual induction. Recheck `ag_enabled` and full collection. |
| `Equivariant.lean`, `Group.lean` | Use `ORel` for `SemRel.call`. For clean lists use renamed permutation and `PRel.oneOf`. When both lists fail, forwarding preserves a failing event on each side even if every successful continuation stops. Rebuild `stepD_rel`, action and evaluator equivariance and downstream symmetry reduction. Permutation does not justify ordinary first-success semantics. |
| `Discipline/Discipline/{Sound,Init}.lean` | Five operation cases and two constructor paths invert successful binds. Replace the clean-callee inference with the successful-event lemma below. In the reverse direction split on explicit collection, inject an error event or use clean membership. Keep `call_sem_noerr` restricted to clean calls. |
| `Pipeline/Pipeline/Lowering/{SimS,SimEn}.lean` | In `simS_bind` derive callee cleanliness from `NoErr` by forwarding any failing run, then use the clean case. In `enS_bind` the old inference of clean collection is invalid. Prove that the tail local yield preserves `firstOk` at positive budget with an in-range slot. Exclude budget zero and bad arity via the leading error. Apply the body hypothesis directly. |

**Budget obligation.** `OLe` fixes only the prefix before a budget error.
For example `[budget, ok v]` is related to `[]`. Discipline needs the
successful event even when some other branch ran out of budget. Strengthen
the induction with inclusion of all successful events from lower to higher
budget. For the prefix component use `OLe.flatMap` on identical inputs and
split changed inputs at the budget event, which forwards unchanged as a fault.
For inclusion, invert successful flat-map membership into a callee success
and a continuation success, then transport each by induction. Apply the
one-budget increase and `mem_outs_iff` to obtain a top-level callee run.
Keep the stronger equality of complete runs conditional on clean collection.

Rebuild `Cert/Cert.lean` (especially the axiom reports at lines 38 and
70–75), Discipline and Pipeline on hosted runners. Check downstream
`Lowering/{LiftS,SimMatch,SimMaps,Verdict}`, `IR/{SimA,Sym}` and
`Surface/Tr/Preservation` ordered and scalar controls for unfolding changes.
Compare the measured fixture suite by observer and mode. Require fresh
integrated containment checks before any rollout. The Lean ordering proof
does not establish compiler correctness for Rust gates, effect-specific
commit points, fairness, guard coverage or refinement instrumentation.
