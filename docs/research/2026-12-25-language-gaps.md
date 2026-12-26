# Language gaps in the experimental source checker, 25 December 2026

[F0030](../F0030-proof-direction.md) records the decisions. This snapshot measures f0 at `e693d3723` (the past operators in [PR 768](https://github.com/vrai-lang/vrai/pull/768)). [F0019](../F0019-surface-semantics.md) distinguishes refusing a feature that Rust lowers from reaching a search limit. Only f0 counts toward language support. Pipeline is a comparison.

## Reading the results

* The reader returned a plan for 287 of the 294 identities (including assumption checks). `coffee_can::three_thousand_beans` timed out in the probe. Of six refusals, `ewd998_chan::trace` uses `log`, `internal_memory::live` uses a fairness as a property, and Rust also refused `ddmin_unbounded`. The set budget stopped `game_of_life::four_by_four`, `token_ring::six` and `elevator::safety_large`.
* Of 155 temporal requests, 66 have an ordinary reading and 14 a past or deadline reading. The 66 include 19 recovered through the alternate fairness reader. Open by first blocker are 24 under constraints, 24 with formula quantifiers, 21 branching or probabilistic, one with a two-state predicate and five in refused or unmeasured models. A reading alone establishes no verdict.
* Of 264 probes, 253 passed the Rust front end. Among those, Pipeline translated 16 that f0 did not read and 31 more where f0 reported a property status other than ordinary or past on its first route. In the other direction, 40 passed that f0 screen and had a recorded Pipeline refusal. Blank Pipeline results count in neither direction. This compares reader output only, before alternate fairness recovery or checking whether Pipeline gives a property meaning.
* The corpus misses whole library surfaces, including methods on `Option` and `Result`. Probe those separately. Even success on all observed combinations would leave arbitrary compositions untested.

## How far each route reaches

A proof may avoid listing states while fixing every parameter. Each CLI proof fixes the latter.

| Route | Reach at this revision | Limits |
|---|---|---|
| Listed states | Finite closure, trace replay, supported temporal and refinement claims | Closure cap 2,000. Smaller temporal budgets below |
| `v11_sym` | Inductive safety, deadlock checks, steps and plain refinement obligations | Fixed domains and supported operators. May split on values. Source declarations and discovered invariants have different provenance |
| `v11_rank` | One declared ranking for a property under weak fairness | Always projected, as in `ewd998::small_live` |
| [Progress rules](../../formal/experimental/f0/frontend/v11_progress/auto/README.md) | Weakly fair progress using an invariant, region, rank and helper | Separate experiment. Fifth run won one of 14, plus one development example |
| Normalization | Handlers, generics, imports | Translation alone never decides a property |
| Family theorem | [Stock](../../formal/experimental/f0/parametric/README.md) for every admitted starting stock, [transaction commit](https://github.com/vrai-lang/vrai/blob/7f27bcb347fde5f4e6840429b416e82eab80bf77/formal/experimental/f0029/FamilyCommitSafe.lean#L27-L39) for every positive manager count | Hand-written examples. The second is on a parked branch. Neither is a family route in f0's CLI |

[Hosted run 51806873653](https://github.com/vrai-lang/vrai/actions/runs/51806873653) at `d0b62e03b` gave 81 Full, 3 Full constrained, 58 projected, 58 refuted, 7 assumptions checked and 87 unverified. Joining shard results to the [state inventory](../../formal/experimental/f0/frontend/ledger/coverage.tsv) gives 16 positive induction results with **exact** counts above 2,000 (4 Full, one Full constrained, 11 projected). The lower-bound row `internal_memory::two_procs` reported Full but failed the baseline’s ordinary ledger assertion (“a symbolic proof that no ledger has”). Keep this raw outcome separate from accepted proof credit. Across all sizes induction accounted for 29 Full, one constrained and 11 projected. The [run summary](https://github.com/vrai-lang/vrai/actions/runs/51806873653) exported 28 candidates. An induction label alone cannot rule out enumeration in a subproof. In the separate [CLI snapshot](../../formal/experimental/f0/frontend/cli/corpus.tsv), the state limit accounts for 72 of 82 unverified.

In the tables, **symbolic rule** means a route without a state-list limit in the relevant evaluator. Other budgets still apply. “By cases” needs known operands or splitting values. “List only” describes the measured route. A dash means unread or inapplicable. The operator assessment comes from `SymEval.sapply` and CLI inspection. The tables summarize existing results and source inspection.

## The past-time operators without a list

Two proposed extensions for fixed constants. Neither establishes a theorem across parameter values.

**Existing semantics.** The meaning in `V11Past` is about every behavior and lists nothing. `memo_sat`, the theorem that a history bit says what the past was, is independent of the size of the state graph. Only the certificate (`recalls`) lists states. Preserve that meaning and check the statement dependencies again.

**Route 1: `previously(p)` with a plain predicate `p`. No history variable is needed.** `always(f)` is then the same as three conditions on reachable states:

| Condition | With `previously` | With `weak_previously` | Checked by induction today |
| --- | --- | --- | --- |
| `f` at each start | the operator is false | the operator is true | yes, as the check of the starts |
| `f` after each step from `s` | the operator is `p(s)` | the same | yes, as a step property |
| `f` after a stutter in `s` | the operator is `p(s)` | the same | **not by the step check**, which lets an unchanged state pass. It can be stated as an invariant |

One consequence: `always(q ==> previously(p))` can hold only if `p` is true in every reachable `q` state, because a stutter puts that state after itself.

**Route 2: any nesting, also together with `once`, `historically` and `since`.** Keep one Boolean beside the state for each part of the formula that the update needs. `Past.first` gives the start values and `Past.next` the update on each step and each stutter. Then prove an invariant over the state and these bits that implies the property.

- **Keep these bits in the proof.** A stutter leaves the state as it is, so a ghost field cannot take the update that `previously` needs there. If it did change, it would make a new state and alter what `prev_distinct` says.
- **The idea already works where the author writes the ghosts.** `history_idioms::clean` has a ghost bit and an invariant for each of `once`, `historically`, `since` and `prev_distinct`. The hosted run reports induction for it.

**What route 2 takes:**

1. A soundness theorem: if the invariant holds at the start and is kept by each step and stutter, the property holds of every behavior. `memo_sat` gives most of it.
2. A symbolic check with cells for the bits, and with the stutter as a step of its own.
3. The binding to the source without listing the starts. `ProgressBind.safeT` does this for the older temporal claim and is the pattern.
4. Rules in the proposer for clauses such as "in this state the bit is true".
5. The CLI: `check.py` and the binary accept a result about the past only from the engine `finite`, and the form audit calls every claim about the past unclassified.
6. Controls that must fail: a wrong start value, a missing stutter and a bit that is updated late.

Route 1 needs 1, 3, 5 and 6 in a smaller form, and no bits.

**Expected gain in the corpus.** No new coverage demonstrated. No corpus model uses the two operators, and the 11 models with a past or deadline reading have at most 27 states (`history_idioms::ship_held_native`). Route 2 would also serve the 12 requests with the other four operators. Deadlines need a different rule, a bound on the changes that are left. Route 2 covers route 1.

## How this was measured

The Rust probe used `surface_ast_dump` with default features at `b6bd617d4`. The f0 probe ran the CLI reader stages (`Report.formOf`, `prepare`, `readC`, `readS`, `answers`, `behaviors`, `timely`). Pipeline used `trcensus` and `props` from a different build. These are mixed-revision observations, unsuitable for a release parity claim. See the [Pipeline inventory](../../ci/temporal_inventory.txt).

Settings and syntax counts use the 287 entries in the syntax inventory, following [scope_counts.py](scope_counts.py). Flagged examples outside it are identified directly in source. A name in a file can be unused by a particular model. The [family census](2026-12-25-family-census.md) instead classifies duties per selected model. The temporal table counts property occurrences. “Settled” means a projected result in the hosted baseline. Other duties can still be open.

## Proof status of the two tiers

| Tier | What a verdict is | What is not proved |
| --- | --- | --- |
| f0 v1.1 (`formal/experimental/f0`) | A kernel-checked theorem about the decoded source graph for the selected model | That its reading equals `lower.rs`. The CLI withholds a verdict that the Rust engine contradicts. The [review packet](../../formal/experimental/f0/frontend/review_v11/README.md) is unsigned and inactive |
| Pipeline (`formal/Pipeline`) | The result of a checker with a soundness theorem over the translated typed model | That the translation keeps the meaning of the source, beyond fragments (#248 and #249, F0028). `ci/lowercheck_proved.txt` lists 204 lowerings |

## Features behind a build flag

| Flag | Form | f0 | Pipeline | Corpus models | States beyond the limit (f0) |
| --- | --- | --- | --- | ---: | --- |
| `experimental-struct-lets` | `let State { x, .. } = self` | reads | reads with `--experimental-struct-lets` | 4 | **symbolic rule**. `order_pipeline::validated_orders` is proved by induction |
| `experimental-generic-functions` | `fn f<T>(..)` | reads, by copies for each type | refuses | 2 | list only |
| `experimental-ghost-carriers` | `#field` | reads, but the CLI is built without the flag, so the engine refuses first | translator reads the probe | 2 | not reached, the engine refuses first |
| `experimental-ghost-carriers` | `covers = [..]` | **refuses the model** (`unknown: covers`) | refuses | 0 | - |
| `experimental-action-guards` | `match` with `if` in an action | reads | not measured | 0 | symbolic rule, untested |
| `experimental-predicate-patterns` | `always(fn(State { x }) { .. })` | leaves the property open | not measured | 0 | - |

Feature flags in this table describe the measured builds.

## Temporal properties

Requests and models are from the corpus. "Settled" counts the models that f0 already ends as `verified-projected`.

| Form | f0 | Pipeline | Requests / models | Settled | States beyond the limit (f0) |
| --- | --- | --- | ---: | ---: | --- |
| `always`, `eventually`, `leads_to`, Boolean combinations, nesting | decides, finite, with weak and strong fairness | decides common shapes, others "not a checked shape" | 66 / 47 | | list only in the CLI (512). Outside it a **rank rule** for weak fairness, with proposals by hand |
| `always` of `once`, `historically`, `since`, `prev_distinct` | decides without fairness, constraint or symmetry | no meaning | 12 / 9 | | list only (512) |
| `within(k) { leads_to }` | the same | no meaning | 2 / 2 | | list only (512) |
| `previously`, `weak_previously` | added by #768, the same | no meaning | 0 / 0 | | list only (512), see [proposal](#the-past-time-operators-without-a-list) |
| Any property of a model with `constraints` | open on the finite route, with a separate ranking route | open (`constraints not supported`, see inventory) | 24 / 22 | 13 | **ranking**, for one form: `leads_to` with one weakly fair action |
| `all x: T { formula }`, `exists` outside a predicate | **open** | `all` decided, `exists` "not a checked shape" | 24 / 14, plus 5 constrained with a quantifier at the root | 5 | - |
| `possibly`, `possibly_fair`, `possibly_next`, `always_branch`, `inevitably`, `potentially_always`, and `within(k)` of them | open | no meaning | 13 / 11 | 11 | - |
| `almost_surely`, `positively_all`, `positively_exists` | open. `random` itself is read as a choice | no meaning | 8 / 5 | 5 | - |
| Predicate of two states, `always(fn(s, t) { .. })` | open | decides (`hour_clock::live`) | 1 / 1 (`hour_clock::live`), more under a constraint (`replicated_log`) | 1 | - |
| A predicate closure with a written result type, `fn(s: State) -> Bool { .. }` | reads | **refuses the model** | not counted | | as the same property without it |
| `within(k) { always(..) }` | open | no meaning | 0 | | - |
| `weakly_fair(..)`, `strongly_fair(..)` as a formula | open | no meaning | 0 | | - |
| A function to `Fairness` in `properties` | **refuses the model** | no meaning | 1 / 1 (`internal_memory::live`) | | - |
| Past or deadline with `fairness` | open | no meaning | 0 | | - |
| Any property of a model with `symmetry` | open | reads | 0 | | - |
| `properties = [always(..)]` written in place | **refuses the model**, except `eventually(State::p)` | no meaning | 4 / 4, all of the form that is read | | as `eventually` |
| A property that is a free function, not `State::p` | **refuses the model** | decides | 0 | | - |

## Settings

| Setting | f0 | Corpus models | States beyond the limit (f0) |
| --- | --- | ---: | --- |
| `invariants`, `step_properties`, `constraints`, `step_constraints`, `terminal`, `deadlock`, `assumptions` | decides | 196, 47, 35, 1, 19, 114, 96 | **symbolic rule** for supported state and step checks. For `step_constraints` the checker has a rule, but the proposer makes no attempt. `assumptions` are evaluated, there are no states |
| `refines` | decides, also with the fairness of the spec. Open under a constraint for the fair part | 33 | **symbolic rule** for starts and steps. List only for the fairness of the spec |
| `fairness`, with binders, closures and `changes:` | alternate reader covers additional forms, subject to the property restrictions above | 104 | as the property that needs it |
| `symmetry` | decides for one atom type of at most 6 atoms, without constraints, steps or requests. Else omitted | 16 | list only for the claim about orbits. Induction proves the same model and omits the symmetry |
| `inductive` | omitted from the claim | 11 | an invariant that induction may start from, still omitted |
| `rankings` | the first readable entry, only in a symbolic proof | 4 | **symbolic rule**, this is the ranking: one level, one weakly fair action |
| `hidden` | omitted | 2 | - |
| `expect = invariant(f)`, `property(f)`, `step_property(f)` | omitted, named in the scope | 43 | - |
| `expect = ok`, `deadlock`, `empty_init` | **refuses the model** | 0 | - |
| `view` | **refuses the model** | 0 | - |
| `log` | **refuses the model** | 1 | - |
| `inputs`, `environment` | **refuses the model** | 0 | - |

Translation of a setting alone does not establish its effect on a verdict.

The [26 December ranking check](2026-12-26-declared-rankings.md) distinguishes
the first readable entry on the fallback route from the entries tried by the
proposer. It identifies which declared targets the single-entry theorem excludes.

## Types and declarations

| Feature | f0 | Pipeline | Corpus models | States beyond the limit (f0) |
| --- | --- | --- | ---: | --- |
| `Int`, `Bool`, `Nat`, ranges, atoms, structs, variants, aliases, tuples, `Option`, `Set`, `Seq`, `Map` | reads | reads | most | **symbolic rule** where representable. The elements of a set and the keys of a map must be known, and the CLI allows sequences of up to 8. Unbounded integer domains need a different representation |
| `u8` to `i64`, checked, wrapping and saturating arithmetic | reads | reads | 4 use `u8`, 4 `u64` | **symbolic rule** for checked arithmetic. Wrapping and saturating: by cases |
| `Rational` | reads | **refuses** | 10 name the type | by cases |
| `f8`, `f16`, `f32`, `f64` | reads the tested operations | **refuses** | 5 name `f32`, 3 `f16` (`f8`, `f64`: 0) | by cases |
| `String`, `Char` | type, equality, `len`, `is_empty`, `chars` | **refuses** | 2 | by cases, equality has a rule |
| `Result` and `let x = f()?;` | reads | reads | 2 | symbolic rule, untested |
| `?` inside an expression, `?` on an `Option` | **refuses** | **refuses** | 0 | - |
| Effects and handlers | reads the 8 corpus models. Some test sources are refused | reads them (F0019 ledger) | 8 | list only. The normal form alone proves no request |
| Generic structs, variants and impls | **refuses** | reads | 0 | - |
| Pure traits and laws, `impl Int { .. }` | **refuses** | reads | 0 | - |
| Derived fields, `struct S { a: Int, b: Int = self.a }` | **refuses** | reads | 0 | - |
| Recursive variant | **refuses** (`fuel`) | **refuses** | 0 | - |
| Function values: a constant or a parameter of type `fn(..)`, `let f = fn(..)` | **refuses** without generics | **refuses** | 0 | - |
| A free action called from an action | **refuses** | reads | 0 | - |

## Operators and methods

Rows without a usage count describe probes. Absence of a named example does not prove absence of usage.

| Feature | f0 | Pipeline | States beyond the limit (f0) |
| --- | --- | --- | --- |
| `+ - * / %`, comparisons, Boolean operators, `==>`, `in`, set and sequence operators, quantifiers, `choose`, `sum`, comprehensions, `maps` | reads | reads | **symbolic rule** for linear arithmetic, `/` and `%` by a positive constant, comparisons, `in`, union, difference, `sum`, `choose`, quantifiers over known elements or a supported bounded range. By cases: a product of two unknowns, intersection, subset, `remove`, `min`, `max`, `subsets`, `maps`, `slice` |
| `& \| ^ << >>` on bit vectors, `to_u16()` from another width | **refuses** | reads | - |
| `-9223372036854775808`, and an unsuffixed literal set beside a bit vector (`x in {1, 4}`) | **refuses** | reads | - |
| `Rational`: `num`, `den`, `abs`, `trunc`, `round`, `is_int` | **refuses** | **refuses** | - |
| `String`: `byte_len`, `bytes`, `contains`, `starts_with`, `ends_with`, `concat`, `slice`, `<`, `++`, `from_chars` | **refuses** | **refuses** | - |
| `Char`: `code`, `len_utf8`, `is_ascii`, `to_string`, `<`, `from_code` | **refuses** | **refuses** | - |
| A `Char`, `String` or float literal as a pattern | **cannot decode the graph** | **cannot decode the graph** | - |
| `Set`: `map`, `filter`, `flat_map`, `any`, `all`, `count` | **refuses** | **refuses** | - |
| `Seq`: `map`, `fold` (2 models) | reads | **refuses** | list in this probe |
| `Seq`: `all` (2 models, inside a generic source) | reads there. **Refuses** the probe with `any` and `all` ("a closure escapes") | **refuses** | list only |
| `Seq`: `filter`, `flat_map`, `find`, `count` | **refuses** | **refuses** | - |
| `Map`: `map_values`, `filter`, `any`, `all` | **refuses** | **refuses** | - |
| `Option`: `is_some`, `is_none`, `unwrap_or`, `map`, `and_then`, `filter` | reads since this note ([controls](../../formal/experimental/f0/frontend/v11/controls/library/run.py)). Now also reads computed defaults of `unwrap_or` | **refuses** | not measured |
| `Result`: `is_ok`, `is_err`, `unwrap_or`, `map`, `map_err`, `and_then` | reads since this note, including computed defaults | **refuses** | not measured |
| Relations: `closure`, `reachable` (2 models) | reads | **refuses** | by cases |
| Relations: `domain`, `range`, `transpose`, `join`, `rclosure` | **refuses** | **refuses** | - |
| `Option::Some(x)` with its type | **refuses** | **refuses** | - |
| `enabled(..)` (15 models) | reads | reads | **symbolic rule** |
| `steps_to(..)` (10 models have it in the file) | **refuses**, reached by one model, `braf::braf` | reads | - |

## Limits

These end as unverified, not as a refusal of the language.

| Limit | f0 | Rust |
| --- | --- | --- |
| States of a replayed closure | 2,000 (`Select.replayable`) | memory |
| Elements of a listed set, a range, `subsets`, `maps` | 4,096 (`V11Core.budgetSet`) | 16,777,216. `subsets` of at most 20 elements |
| Depth of evaluation | 1,024 (`V11Core.budget`) | 100,000 calls |
| States searched for a temporal property, the past or a deadline | 512 (`Select.searchable`) | not checked |
| Arcs in a temporal proof | 1,250 (`Select.arcs`) | not checked |
| Histories in a proof of the past | 4,096 (`Select.histories`) | not checked |
| Named formulas inside one another | 32 | see `V11Temporal.lean` for the intended correspondence |

See [Select](../../formal/experimental/f0/frontend/cli/Select.lean) and [V11Core](../../formal/experimental/f0/frontend/v11/V11Core.lean). The [finite measurement](2026-12-25-finite-cap.md) varies the closure cap separately.

## Potential gains, with overlapping blockers

1. **Branching time and probability in f0**: 21 requests, 16 models, all with settled states. Finite certificates over the same state list. F0019 already asks for both.
2. **Properties under a state constraint**: 24 requests, 22 models, 13 settled. Preserve Rust’s boundary checks.
3. **Quantified properties**: 24 requests on 14 models without a constraint, 5 settled (including `hour_clock::live`, which also needs a two-state predicate). The domains are finite, and the Pipeline decides `all` today.
4. **The closure and `Option` / `Result` methods**: no corpus model, but relevant outside the corpus. Most are a comprehension, a quantifier or a match that f0 already has, so they can be read as such, with one theorem for each.
5. **Whole-model refusals by a setting** (`expect = ok`, `view`, `log`, `inputs`, a property in place): small, and each costs a user every verdict on the model.

**Why 14 models rather than 13?** Outside constraints, 23 requests on 13 models have a quantifier at the root. [`bcast_folklore::four`](../../spock/specs/bcast_folklore.spock#L158-L165) adds one request, `reliable_chan`, with `exists` inside `always`. Including it gives **24 requests on 14 models**. Five more requests with a quantifier at the root count under constraints first. Of the five projected models in the 14, `hour_clock::live` also needs a two-state predicate. Only four are projected without that additional blocker.
