# Ordered action calls in the Lean IR evaluator

[#522](https://github.com/vrai-lang/vrai/issues/522) integrates the
[#608](https://github.com/vrai-lang/vrai/issues/608) evaluator at `b521fe3f3`
onto `2db55beb7`. This affects [F0018](../F0018-verified-pipeline-plan.md)
and the IR boundary of [F0019](../F0019-surface-semantics.md). Both certificate
providers retain containment on executed IR. B0 stays frozen.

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

The CP12 total was **36 distinct axiom reports**. The focused
`spockir-bind-order` gate accounts for 21 in `SpockIR.BindOrder` alongside
24 guards. A separate downstream check added nine reports from `Discipline`
and six from `Pipeline.Lowering`. The hosted Pipeline audit and the installed
statement audits are separate from this count.

`just spockir-bind-audit-input OUT.lean` writes the combined check for use
with the compiled packages. A guarded rerun printed all 36 reports, using
only `propext`, `Classical.choice` and `Quot.sound`.

The focused gate imports `SpockIR.Equivariant`. One paired guard evaluates the same expression with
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
`Pipeline.Lowering.Verdict`. The [hosted Pipeline build and axiom audit](https://github.com/vrai-lang/vrai/actions/runs/50752923163)
and the [current and pinned lowering fixtures](https://github.com/vrai-lang/vrai/actions/runs/50752924780)
passed at `428cd1c72`. The paired guard at `7d9272bdf` is a separate test.

## Reproduction

The hosted Linux recipes in [ci/experimental/streaming-bind](../../ci/experimental/streaming-bind/justfile)
run in fresh scratch space. Only replay needs the second checkout supplied
by the lane workflow. Results below are historical evidence from the original
experiment. The integrated workflow repeats these checks on the actual tree.

* `replay` takes OPS-101 at `141b63ede`. It pins both Rust trees across #598,
  rebuilds the CLI and compares all CLI observations byte for byte with the
  pinned TSV. Both Lean arms use the original probe and reader. The replay
  compares category, fault identity, failing state trace and emission count
  through the first problem. It requires exactly the original six differences
  on the base. The old predictions in the probe's last column are informational.
  The two flat controls must also disagree under the old collected reading.
* `audit` checks the names and axiom sets of all 36 focused endpoints.
* `pins` checks the 364 foundation inputs and 324 staged modules. It rejects
  a stale evaluator digest, a changed staged evaluator and both pre-containment
  Lost Update certificates under the installed refusal check.
* `installed` builds directly from this checkout. The nine changed hashes
  (seven SpockIR files, `SimEn` and `SimS`) reproduce the previously tested
  foundation and installer digests. No overlay, policy edit or prebuilt
  module is needed. The historical transaction check repeats with a fresh nonce.
* The replay also times six alternating pairs per branching case after
  warmup, reporting Linux wall time and maximum RSS separately from the
  earlier Mac CPU measurements.

### Ordered replay

[Hosted replay at `5cc9758d4`](https://github.com/vrai-lang/vrai/actions/runs/50756852568/job/156626429454)
reproduced the unchanged Rust TSV (SHA-256
`9c62f1923c37415cb1f47ca916a051e5f002d00e36399c34d01efe66f0d44aea`).
All 27 comparator tests passed. Agreement rose from 8/14 to 14/14 on
the nested cases. Both flat controls passed in both arms, giving 16/16
on the repaired evaluator.

| Former disagreements | Repaired observation |
| --- | --- |
| `caller_fault_first`, `enabled_guard_then_bind` | Division by zero precedes overflow. |
| `no_caller_fault`, `constraint_excluded` | One successor is emitted before overflow. |
| `invariant_vs_callee_fault`, `constraint_excluded_invariant` | The invariant fails on the trace from MAX to zero after one emission, including when zero is excluded. |

Each timed process ran 64 copies of the 16 exported inputs. After one
warmup pair, eight alternating pairs gave median wall times of 0.47 s
and 0.67 s (+42.55% paired median). Observed ranges were 0.46–0.47 s and
0.66–0.67 s. Paired median absolute deviation rounded to zero at the
timer's 0.01 s resolution. Maximum RSS was 380,604 and 380,632 KiB.
Every batch reproduced its own arm's complete output. This measures
startup, JSON, Lean evaluation and serialization together. The repaired
arm can reach additional states and print more events.

### Contained installation

The [fresh overlay](https://github.com/vrai-lang/vrai/actions/runs/50756852568/job/156626429159)
matched the [containment baseline](https://github.com/vrai-lang/vrai/actions/runs/50744537919/job/156587213622).
The old source pin rejected the candidate. After applying the test-only
pin, the installer rebuilt 324 shared modules. The three targeted Rust
test groups passed 50, 7 and 7 tests. The installed checks rejected missing
successors, disabled policy and incomplete inventory. All five captures
passed the eight-endpoint statement audit.

* `halt` issued a certified violation (engine 11, strict 1).
* `one_proc`, `two_procs`, `three_rms` and `mc` returned strict 15 with
  no claim. The fresh transaction repeat did too. Their `ReceiptFor` checks
  exercise historical proofs only.
* On the same installed CLI, `enabled_through_bind` returned legacy
  `--certificate` exit 22 without a file and strict exit 15 without
  evidence or a claim. The ordinary engine exited 0. Both fresh strict
  packets bound the executed IR digest
  `78d5a6632d3d5153c4c47f571c824127e52a8cab9cc4eae76f7ca91df8f970b2`.
  The test followed the enabled target to its bind and two-way callee.
* The strict acceptance tests also supplied matching positive process
  verdicts from an alternate provider for a closure and an invariant
  violation. Both were rejected for nested action continuations.

The two separate hosted runs took 479.6 and 463.3 seconds for shared module
compilation, 33.76 and 35.55 seconds for the installed `halt` check, and
about 1.97 GB peak child RSS through that check in both. These are single
observations on separate runners. Only the paired experiments estimate
variation.

### Cost of unobserved branches

`just spockir-bind-stress-inputs OUT` writes two standalone checks. Each
imports only `SpockIR.Eval`. On the same Mac, six alternating pairs of
guarded single-threaded Lean 4.37 checks used the pre-repair evaluator
(`36991ee83`) and the repaired evaluator (`7d9272bdf`). Timing includes
the Lean process startup and elaboration. For each of 8,192 inputs the
callee yields eight times and each continuation yields eight times.
`Early` prepends an overflow to the callee. Both versions must collect the
same first error there, and collect 64 results in `Clean`.

| Case | Median CPU seconds, base → repaired | Median paired CPU change | Paired MAD | Maximum RSS, base → repaired |
| --- | --- | --- | --- | --- |
| Clean | 2.225 → 2.210 | −0.70% | 0.75 pp | 277.6 → 277.8 MB |
| Early | 0.379 → 2.170 | +469.12% | 13.79 pp | 277.7 → 277.9 MB |

The clean difference falls within the observed variation. Early faults
can cost substantially more. Previously a callee fault discarded all
yields before continuation expansion. Now the raw list includes later
blocks, even when collection only needs the first error. An optimization
would need to prove an observer can stop at the right prefix while
preserving the full list for clients that require it, including successful
membership after a budget error. These are Lean costs, independent of Rust
execution speed.

## Remaining adoption requirements

* Keep executed-IR containment for all providers. The comparison uses a
  bounded one-field probe, with a single invariant where present. It does
  not compare exact error spans, arbitrary invariant selection, every
  unobserved suffix or compiler instrumentation. Rust compilation and
  traversal still need correspondence for gates, effect-specific commit
  points, fairness, guard coverage, refinement and symmetry modes.
* Review the integrated foundation manifest and installer pin together
  with the cold install results. The separate experimental translator pins the seven
  SpockIR files in `ci/experimental/translator/modules.tsv` and pins that
  manifest transitively. Its owner must revalidate that chain before use.
* B0 stays frozen. At `cd26ecc94`, both B0 profiles include the nine
  changed modules. Three of the nine unsigned statement inventories list
  `SpockIR.Eval`, `Pipeline.Lowering.SimEn` and `Pipeline.Lowering.SimS`
  as owners (`attach`, `checkedPacket`, `Run.verified`). This is a static
  overlap check. Before adoption, independently review the exact dependency
  and definition changes for all nine roots on both B0 controls. Recheck
  the compiled gate's proof and import closures, the legacy exclusions,
  the 386-module reference and 393-module source library freezes, both
  source pins and the paired corpus evidence. A matching owner list alone
  cannot establish unchanged meaning.
