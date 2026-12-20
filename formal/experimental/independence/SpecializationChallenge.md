# SI-05 discovery results and controls

The [frozen protocol](SpecializationDiscoveryFreeze.md) at `731b4be7a` defines
the first independent run. The subsequent controls use new source files,
a different model and separate output directories. They do not take a
submission path. The implementation and the author guide remain frozen.

## First submission

The independent author received [only the guide](AuthorGuide.md) and
submitted three versions of `Meters` without running the tools. The host
recorded the first result on [#584](https://github.com/vrai-lang/vrai/issues/584)
and [#551](https://github.com/vrai-lang/vrai/issues/551). The submitted
bytes and the retained source snapshots have matching SHA-256 digests.

| Entry | SHA-256 | Production | Discovery | Lean seconds | Peak bytes |
| --- | --- | --- | --- | ---: | ---: |
| Original | `2e44e4f6e8df0b3dd802b93081bf281796722d0b8b4977cdaf164f8c0dd1614f` | Accepted | Accepted | 0.516 | 590282752 |
| Reordered | `2d6e9c3f79ba9822d218d81b572e789024b873f66c0c05283304fcc1f5fd4302` | Accepted | Accepted | 0.497 | 590249984 |
| Nested | `8fc977391218c346a0ff1d762f3997b37f7ca0e7186ad815056175785ef36ab1` | Accepted | Unsupported | 0.508 | 582483968 |

Moving the uncalled function across the state implementation exchanged the
`Gate<Int>` and `Gate<Nat>` allocation slots. Both orders retained four
occurrences, five predicted visits, two allocations, four queued methods
and five then one polls. All four translations agreed by key. The scalar
provider emitted evidence for all four occurrences in each order. The two
literal calls evaluated to 3 and 10 in both the provider and production.
The remaining calls depend on a field or a parameter.

Lean observed initial value 3, safety and a stuttering transition in both
orders. Both single-worker Rust checks reported one distinct state and
two generated states. Rust lowering and Lean production checking accepted
the nested call. Discovery returned the unsupported-syntax gap without an
observations file. No handwritten catalog, request list or model-specific
Lean entered the experiment.

This is evidence for one independent model. The [independence theorem](SpecializationDiscovery.md)
compares a selected translation with schedules retaining that hit at common
fuel. Its observation result requires a **common environment and enclosing
model constructor**. Universal reconciliation of in-scope production
successes remains open. These controls exercise the experimental F0029
provider boundary and leave the installed driver unchanged.

## Separate controls

The [recipe](SpecializationChallenge.just) generates six `Audit` sources.
A repeated request, a second owner with the same method spelling and an
uncalled sibling let the controls change one fact while retaining the
others. The submitted model has no narrowing site. In `Audit`, a read of
an `Int` parameter requires narrowing in the `Nat` specialization only.

### Caller and budget results

[Caller controls](SpecializationChallenge.lean) compare each rejection
with the production checker, including file, byte span and message. Rust
lowering independently checks acceptance or diagnostic text. Every smaller
nonnegative budget must exhaust the first drain. The boundary budget and
the default must give the indicated result.

| Source | Committed jobs | First sufficient budget | Result |
| --- | ---: | ---: | --- |
| Original and reordered | 5 each | 6 | Accepted with four sites and three allocations |
| Bad caller before or between requests | 2 each | 3 | Only the uncalled sibling survives rollback. Expected Bool, found Int |
| Bad queued method | 5 | 6 | Expected Int, found Bool |
| Bad queued method and later invalid caller | 3 | 4 | The earlier queued error wins despite being collected later |

All 28 shorter budgets exhausted. These checks include the final empty
poll. On the actual post-lowering state, the empty second drain separately
exhausts at zero and completes at one. The two drains share a budget
parameter, so reducing it to zero at entry would stop in the first drain.

### Recording controls

[Mutation checks](SpecializationChallengeCorrupt.lean) start from each
accepted execution, mutate a copy and call the frozen `reconcile`. These
are synthetic changes to production records. Only the specified audit gap
passes. A rejection, exhaustion or successful reconciliation fails the test.

| Expected gap | Mutations per order | What changed |
| --- | ---: | --- |
| `references` | 4 | Remove one repeated call, redirect to another owner or argument tuple, change only caller reference order |
| `queues` | 8 | Duplicate an allocation in either snapshot, change owner or type in the origin table, change a polled substitution, reorder jobs, remove either final poll |
| `reads` | 5 | Share a conditional stamp or change one of the four conversion placements below |

All 34 corruptions were rejected across the two orders. For conversions
the test also checks the exact affected method keys and evaluates the
translated body on −7 before any enclosing return check. The source
provider must retain its clean results for every mutation.

| Conversion record | Nat body | Int body | Failed read checks |
| --- | --- | --- | --- |
| Clean | Fault | −7 | None |
| Drop Nat marker | −7 | −7 | Nat |
| Add Int marker | Fault | Fault | Int |
| Move Nat marker to Int | −7 | Fault | Both |
| Add ordinary fallback while retaining Nat marker | Fault | Fault | Both |

## Costs and reproduction

Times are individual guard wall times in seconds, rounded to milliseconds.
Peak bytes are the guard's per-process measurements. They include Lean
elaboration and evaluation. They exclude scheduling delays, Rust execution
and the preceding baseline. Each row below runs in a fresh Lean process
with its own working directory. The two helper compilations took 1.520 s
combined with a maximum of 590430208 bytes. The eight checks took 3.577 s
combined, with no guard stops. These are single observations on a shared
host.

| Check | Seconds | Peak bytes |
| --- | ---: | ---: |
| Budgets and diagnostics | 0.542 | 566657024 |
| References | 0.406 | 566673408 |
| Allocations and polls | 0.532 | 566444032 |
| Shared stamp | 0.408 | 566345728 |
| Dropped conversion | 0.419 | 570736640 |
| Extra conversion | 0.433 | 571064320 |
| Moved conversion | 0.412 | 571162624 |
| Ordinary fallback | 0.425 | 570966016 |

From a clean detached checkout on the delivery host, set `OUT` to a fresh
absolute path under `/private/tmp`. Reserve the adjacent script and log
paths. Wait until five-minute load is below 14. The plan builds the
discovery baseline and then runs the separate controls. Run the emitted
commands outside `just` so the delivery guards execute directly.

```bash
(
  set -euo pipefail
  set -C
  just --justfile formal/experimental/independence/SpecializationChallenge.just \
    plan "$OUT" > "$OUT.sh"
  bash "$OUT.sh" > "$OUT.log" 2>&1
)
```

The reported control run used the recipe's `focused BASELINE OUT` form
with the completed pre-submission rehearsal baseline from `237b733be`
and a fresh output directory. The controls use its parser and Lean
imports read-only. The frozen runner and its production dependencies are
unchanged. The full plan above regenerates those prerequisites without
reading the independent submission.
