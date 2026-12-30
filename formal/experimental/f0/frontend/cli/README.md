# Experimental unsigned source checks

Use `just build` here for a checkout-local `spock` with the Cargo features
`experimental-source-certificate`, `experimental-generic-functions` and `experimental-struct-lets`, at
`spock/target/gate/spock`. The build is optimized, because a debug build
spends seconds on a large state set. The default build omits the options and
the engine code behind them. From the repository root, select one source and one model
with `spock check spock/specs/lost_update.spock --model one_proc --experimental-source-certificate`.
The raw certificate bypasses suite grading and rejects unrelated check options.
It emits a single unsigned experimental JSON result and persists no receipt.
`profile` in it names the language features that the build reads beyond the
default ones, the same for every request. With `experimental-source-certificate`
it always has `experimental-ghost-carriers`, so `#field` ghost fields are
state fields, to the engine and to Lean. That feature also makes the loader take
`covers`, whose goals neither searches: `spock check` in this build refuses a
model that sets one (the history family, `experimental-history-goals`, is
separate and not turned on).
No installation, signed statement or production issuer is involved.

| Result | Exit | Meaning |
| --- | ---: | --- |
| verified-full | 0 | State safety, every step property, every refinement and every temporal property that the model sets, under its fairness. Nothing is omitted and the model has no state constraints |
| verified-full-constrained | 0 | Nothing is omitted, but safety, and every temporal property that the model sets, holds only within the listed `constraints` |
| verified-projected | 0 | State safety without the listed settings, under explicit `--experimental-allow-projection` consent |
| refuted | 1 | Checked violation of a state, a step, a refinement or a temporal property, with scope, diagnosis and trace length |
| assumptions-checked | 0 | The model has no states, and every assumption that it lists is true |
| assumptions-refuted | 1 | The model has no states. `failure` names the first assumption that is not true |
| unverified | 15 | No conclusion, with reason, and with scope once the model is linked |

Clap syntax errors retain exit 2. `scope` lists `omitted`, `constraints` and
`pending`. Each setting has its name and zero-based position after linking and
inheritance. Pending refinements also give the target and mapping paths. A
projected or refuted result can list constraints too. No omitted request is
discharged, and `expect` never supplies evidence.

A bare `expect = ok`, `deadlock` or `empty_init` says what a test run should
find, and sets nothing that a check reads. It is dropped unjudged: `omitted`
lists it, so the result is at most `verified-projected` and needs consent, and
`omissions` names it with the reason, `{"test-expectation": "ok"}`. The claim is
[`OmissionStatementV11`](../statement_v11/OmissionStatementV11.lean) around the
statement that the receipt names, and the binary refuses a reason that is not
what the engine read. It says nothing about whether the expectation holds: a
model with `expect = empty_init` and a start gets its verdict. A second
`expect`, `expect = deadlock` beside `deadlock = false` and unknown values
stay refused, as do `view` and unknown settings. Bare `invariant` and
`step_property` expectations have the same omission as their named forms.
The latter requires at least one step property. A model without states
already omits `expect` of any form, and has no `omissions`.

### Experimental post-hoc grades

Add `--experimental-expectation-grade` to the source certificate command,
with the same projection consent. This excludes external hints. The optional
top-level `test_grade` binds the audited request digest and names
[`GradeStatementV11.Claim`](../statement_v11/GradeStatementV11.lean).
Its `grade` gives the inherited expectation position, expected and actual
targets, failure setting and occurrence when applicable, and `matched`.
An absent grade earns no credit. A matching negative test still exits 1.
A mismatch on success still exits 0.

The comparison uses an already audited result. It checks `ok`,
`deadlock`, bare or named `invariant`, `step_property`, `property`, and
stateless `assumption`. The raw claim must leave no requests or settings
open except the expectation itself. A fault cannot witness a false
assumption. Rust checks the original program again with ordinary finite
Spock. A different first failure or unchecked work withholds the grade.
The theorem makes no claim about search order.

The only error eligible for a grade is `EmptyInit` with bare
`expect = empty_init`. A separate job proves
[`EmptyInitStatementV11.Claim`](../statement_v11/EmptyInitStatementV11.lean)
on the original stateful model and imports. It checks the inherited position
and constraints, requires no pending requests or other omissions, and proves
that assumptions held and initialization completed without fault, producing
zero candidates before filtering. Ordinary Spock must independently report
`EmptyInit` with zero generated states, distinct states and depth. A match
leaves f0 unverified (exit 15) without a state receipt. Ordinary Spock still
matches the expectation and exits 150 with `--ignore-expect`. Excluding all
generated starts earns no grade. Only an independently audited projected
success can yield a mismatch for this expectation.

Stateful assumption grades and unsupported proof routes (including probability)
stay open. Run `just grades` after `just build`.

The experimental [inductive claim](../statement_v11/InductiveStatementV11.lean)
reports `inductive` with its position and every method name in source order.
For a state check, Spock starts with the invariants and appends each predicate
of `inductive` that is still missing. The claim checks this expansion against
the source and keeps that order for failures. A proof says the predicates hold
wherever the state check requires them. Whether those predicates by themselves
suffice for induction is a separate question. If the checker cannot establish
the expansion, the setting stays omitted or the check stops.

The experimental [trace declaration claim](../statement_v11/HiddenStatementV11.lean)
reports `declaration only` in both `trace.evidence` and `receipt.trace.evidence`,
even for `verified-full`. Both copies give the positions and ordered names of
`hidden`, `inputs`, `environment` and `log`. An absent setting is null. The
top-level `hidden` listing remains available when declared. Each entry of
`trace.owners` pairs an action under `next` with its giver. All steps still
count for safety, including unlogged ones.

Without `inputs` the test supplies every visible action. Without `environment`
the environment supplies every hidden action. Explicit lists can be empty.
An explicit `environment` needs `inputs`. The system supplies every remaining
action. A decoder takes self and one line, returns the state, and chains calls
from self through the previous result on each path. It can be absent from
`next`. Fault-free execution, trace conformance and quiescence remain open
until replay. A declaration the wrapper cannot bind, including on a rewritten
graph, stays omitted or the check stops.

Use `just exercise-some` groups `trace_roles`, `input_action`, `environment_action`,
`hidden` and `log_roles` to check ownership changes, decoder substitutions,
and violations that require a hidden step.

The experimental [standalone fairness claim](../statement_v11/ContinuationStatementV11.lean)
applies to a finite safety closure with no temporal question or fair refinement.
The `continuation` field lists the checked fairness instances in source order.
The driver records the graph's file paths and a digest under `receipt.continuation`.
The corpus check recomputes it from the request digest, statement, selected model,
paths and file contents, and those instances. Like the other receipts it is unsigned.
For every reachable state, Lean checks that the actions are defined and that
some legal continuation satisfies all instances together. This does not imply
that every execution is fair. Without this evidence the safety proof keeps
`fairness` open. Other omitted settings still require projection consent.

If the claim covers the model's `step_properties`, the result has their position and names under that
key, and `omitted` does not list them. The names can be empty. If the result is `refuted` by a state,
nothing is said about whether the properties hold. If Lean cannot judge one of them, they are an omission like any other. [TASKS_W11C.md](TASKS_W11C.md) has the
details and the 41 results that this changed.

If the model has `refines` and the proof judges them, the result has every request under `refinements`, in the order
of the source:

```json
{"position": 3, "index": 0, "spec": ["spock/specs/lock.spock#main"], "map": ["State", "as_lock"], "standing": "selected", "open": false}
```

`position` is that of the setting and `index` the place in its list, so two equal requests differ. The proof judges a
request whose `standing` is `selected`. One with a `fair` spec needs more (below), and one with `{"unsupported": why}` stays open. A symbolic
proof judges them if every one is `selected`, and otherwise none. A counterexample
decides the request that it names and no other. Every open request is in `pending` too, and as long as there is one,
`omitted` lists `refines` and the result needs consent. A result without `refinements` judges none, and all of them are
pending. [TASKS_W12C.md](TASKS_W12C.md) has the details and what became of the corpus.

A list of `properties` may mix named functions, free functions and inline formulas.
A function returning `Fairness` there asks whether the behavior is fair. It supplies no
hypothesis for its neighbors. The behavior reader can decide some of these requests
under `behavior`. If the ordinary temporal reader decides an entry, the result lists
all of them under `temporal`, in the order of the source:

```json
{"request": "e9ca...", "properties": [{"position": 3, "index": 0, "standing": "selected", "open": false}], "lasso": {"states": [["Closed"], ["Open"]], "back": 0}}
```

`request` is the SHA-256 of the request that the binary sent, and the binary refuses any other. `standing` says whether
[`V11Temporal`](../v11/TASKS_TEMPORAL.md) can judge the entry: `selected`, `constrained`, `reduced`, `{"unfair": why}` or
`{"unsupported": why}`. An entry is `open` if this claim does not decide it. As long as one is, `omitted` lists `properties`
and `fairness`, and the result needs consent. `lasso` is there only if a property fails. It is a whole fair behavior: its
states in order, and the place that the last one goes back to, or null if the last state repeats forever. `failure` is then
`{"propertyFalse": {"position": 3, "index": 0}}`, and nothing is said of the other properties. A result without `temporal`
decides none. [TASKS_W14C.md](TASKS_W14C.md) has the details, the limits and why 95 models still omit theirs.

If it decides one about the past, `always(p)` with `once`, `historically`, `since`, `prev_distinct`, `previously` or `weak_previously`
in `p`, or a deadline,
`within(k) { leads_to(p, q) }`, the result has all of `properties` under `past` instead, those of the older kind too:

```json
{"request": "b26e...", "properties": [{"position": 2, "index": 0, "standing": {"unsupported": "temporal formula at 857"}, "asks": {"within": 2}, "open": false}]}
```

`asks` is `"past"`, `{"within": k}` with the bound of the source, or null for a property that this reader does not judge, and
`standing` is the older reader's word on it. `lasso` is as above. Finite replay checks the histories that reach each state.
Above the state replay cap, [experimental history induction](#symbolic-proofs) can instead prove **all** the past
properties of a model together. Deadlines, mixed claims and refutations still require `finite`. Either proof is about
the requested source with its actual constants.
[`v11_past`](../v11_past/README.md) has the meaning and the checker. The engine refuses them under a fairness or a constraint.
A model with a symmetry, handlers, generic functions or imports leaves them open.

If it decides one about branching time, a Boolean combination of `possibly`, `always_branch`, `inevitably`, `potentially_always` and
`possibly_next`, one inside another too, the first three also within a bound, the result has all of `properties` under `branching` instead, those
of the older kinds and of the past too:

```json
{"request": "7c1f...", "properties": [{"position": 2, "index": 0, "standing": {"unsupported": "temporal operator at 958"}, "asks": "branching", "open": false}], "failing": {"run": {"states": [{"route": "PrimaryDown"}, {"route": "StandbySync"}], "back": 0}}}
```

**Every such result is finite as well, also a refutation**: the proof lists all states, because no single behavior shows that nothing
can be reached. `states` is then how many the model has. `failing` is there only if a property fails, and is one of these: a `run` that never
gets there, for `inevitably`; a `path` to a bad state, for `always_branch`, or as long as the bound of an `inevitably`; or else the `start` where the property is false. The model
is safe then, so step properties and requests of `refines` stay decided, and only the other properties are open.
[`v11_branch`](../v11_branch/README.md) has the meaning, the checker and what stays open.

If the model asks about chances, `almost_surely`, `positively_all` or `positively_exists` over `eventually(P)` with a predicate `P` of one
state, the result has all of `properties` under `chances` instead. `asks` is `"almost-surely"`, `"positively-all"` or `"positively-exists"`:

```json
{"request": "91d0...", "properties": [{"position": 3, "index": 0, "standing": {"unsupported": "temporal operator at 769"}, "asks": "almost-surely", "open": false}], "failing": {"start": {"delivered": false}}}
```

**A verdict is about all positive weights**: one that holds does so for each, and one that fails does so for each. No weight is in the
source, and none is in the result. It is finite, also a refutation, and `states` is how many the model has. `failing` is there only if a
property fails, and is the `start` where the answer is no. One that fails goes first and leaves the others open, also one that holds.
A model with another kind of property beside these, a fairness or a constraint leaves them open.
[`v11_prob`](../v11_prob/README.md) has the meaning and the checker.

If it decides one of a model with `constraints` or `step_constraints`, the result has all of `properties` under `confined` instead:

```json
{"request": "7c1e...", "properties": [{"position": 3, "index": 0, "standing": {"selected": ["invariant"]}, "open": false}], "trace": [{"x": 0}, {"x": 1}]}
```

`selected` says what each part of the property is about, which decides how far a constraint limits it: `initial`, `invariant`, `step` or
`live`. The other standings are `reduced`, `{"unfair": why}`, `{"viewed": [...]}`, `{"vacant": [...]}` and `{"unsupported": why}`. A property
that fails has either `trace`, to a start, a state or a step that breaks it and that the constraints may exclude, or `lasso`, a fair
behavior within them. Such a result is finite, and never `verified-full`: with nothing omitted it is `verified-full-constrained`.
[`v11_confined`](../v11_confined/README.md) has the meaning, the checker and what became of the corpus. Requests with a `fair` spec, a
symmetry, handlers, generic functions and imports leave these properties open.

If the claim decides a request of `refines` whose spec states a fairness, the result has them all under `fair`:

```json
{"request": "5ffd...", "requests": [{"position": 3, "index": 0, "standing": {"selected": [{"position": 2, "index": 0, "strong": false, "names": [], "values": []}]}, "open": false}], "fairness": [...], "vacant": [], "lasso": {"states": [{"x": 0}, {"x": 1}], "back": 0}}
```

`selected` lists the clauses that the spec asks for, one for each choice of values of its binders, with the place of the
clause in the spec. `fairness` has those of the model in the same form, and `vacant` its clauses without any value. The other
standings are `plain` (the spec states none), `{"vacant": [...]}`, `constrained`, `reduced`, `{"unfair": why}` and
`{"unsupported": why}`. A request that is decided has `open` false here and under `refinements`. If a clause fails, `failure` is
`{"fairnessFalse": {"position": 3, "index": 0, "clause": 0}}` and `lasso` is the fair behavior on which it does. If a start or a
step is none of the spec, `failure` is that of any other request and there is no lasso. `omitted` lists `fairness` as long
as a property or a request is open or `vacant` has an entry. [TASKS_W14_15.md](TASKS_W14_15.md) has the details.

A model whose fairness has binders or watches a view, and one that is changed by handlers, generic functions or imports, has
all this in one place, `behavior`, with `properties`, `requests`, `fairness`, `vacant` and `lasso` as above. Its claim has one
reading of the fairness for the properties and the requests. For a counterexample under a `changes:` clause,
the kernel also checks a closed set containing all starts. The model’s fairness must be defined throughout that set.
For a failed fair refinement, the same check applies to the spec at the mapped states.

If the model binds effects to local handlers, the result has them under `handlers`, in the order of the source, each
with its `effect`, its `handler` and the `position` of the binding. The proof is about the normal form that
[`V11Handle`](../v11/TASKS_HANDLE.md) computes, and the theorem is about the source: it says that this is its normal form.
Every position is one of the source, also those of step properties and refinements. A model may have handlers, generic
functions, steps and refinements at once: [`V11Compose`](../v11/TASKS_COMPOSE.md) makes one normal form of all.

For generic functions, `generics` lists each copied `function` and the `name` of its copy with its types,
such as `map_seq<Int, Int>`. The claim says nothing about the uncalled functions listed in `idle`.
When only callbacks generate declarations, both lists are empty and `generated` lists the closure types,
application functions and any folds in declaration order, for example `["Fn?0", "apply?0"]`.
A callback applied in place may generate nothing. If handlers or imports account for the composition
and there are no copies or idle functions, the receipt then omits `generics`.
The proof is about the first-order form that
[`V11Specialize`](../v11/TASKS_GENERIC.md) computes, and the theorem is about the source. Settings keep their positions.
The fairness of such a model, and of one with handlers, is read by `PlacedBehaviorStatementV11`, below. The Rust front end reads generic functions
only with `experimental-generic-functions`, and a struct pattern in a `let` only with `experimental-struct-lets`. Each is a feature of
its own that allows no other new syntax. Without it such a source is unverified.

The separate Cargo feature `experimental-predicate-patterns` allows state
patterns in temporal predicates, independently of struct patterns in
`let`. For example, `always(fn(State { n, .. }) { n >= 0 })`
can now give a verdict on the property itself. The [experimental controls](../v11/controls/predicates/justfile)
exercise both the plain and the constrained readings.

If effects, handlers or generic functions come from other files, the proof is about one flat file that
[`V11LinkImports`](../v11/TASKS_IMPORTS.md) computes, and the theorem says that it is that of these sources. The result has
`imports` with the `origins`: for each position the `file` and `index` in the sources. The binary compares each with the files that it sent.

If the model has a `symmetry` over one finite type and no constraints, step properties or requests, the claim covers it. The result
has `symmetry` with its position, its type and, if the model is safe, the number of states of the unreduced graph. The proof lists one
state of each orbit, and the kernel checks a renaming for every start and step. The cap on states is on the unreduced graph.
Without such a proof the job runs again and gives the older claim, which omits the symmetry.

If the model gets a [symbolic proof](#symbolic-proofs) and has `rankings`, the claim is about the first entry that Lean can read
and the property that it names. The result has them under `ranking`. Such a claim is always `verified-projected`. It covers the fairness, the property if the model has no other,
and `rankings` if that has no other entry. Whatever else the model sets stays omitted. If nothing would be, [check.py](check.py) and the binary
still refuse a full claim, and the model ends as `unverified`.

The experimental [conditional recurrence](../v11_recurrence) result covers one
constrained implication. Both the headline and the receipt include
`conditional_recurrence` with the property `position` and `index`,
`condition: each-guard-eventually-always` and `premise` (default `unknown`).
Each binder assignment must eventually hold on every subsequent step,
with a separate cutoff per assignment. Only checked evidence gives
`witnessed` or `impossible`. Even a vacuous implication can be verified.
No status here asserts unconditional convergence or nonvacuity.

Every conclusion has a `receipt` with the SHA-256 of the `request` and the name of the `statement` that is proved:

```json
{"receipt": {"request": "5ffd...", "statement": "SourceStatementV11.Claim"}}
```

`Report.statement` picks it from the source and the evidence, once for the proposal, the claim and the audit. The binary works out
from the parts of the result which one it must be, and compares the rest of the result with its own model. A result by a statement has at
least one part from each list under "needs", any under "may", and no others:

| Statement | Needs | May have |
| --- | --- | --- |
| `AssumeStatementV11.Claim` | its own `status` | |
| `SourceStatementV11.Claim` | | |
| `StepStatementV11.Claim` | `step_properties` | |
| `RefineStatementV11.Claim` | `refinements` | `step_properties` |
| `TemporalStatementV11.Claim` | `temporal` | `step_properties`, `refinements` |
| `PastStatementV11.Claim` | `past` | `step_properties`, `refinements` |
| `RecurrenceStatementV11.Claim` | `conditional_recurrence`, `confined` | |
| `ProgressStatementV11.Claim` | `progress` | `step_properties` |
| `BranchStatementV11.Claim` | `branching` | `step_properties`, `refinements` |
| `ProbStatementV11.Claim` | `chances` | `step_properties`, `refinements` |
| `ConfinedStatementV11.Claim` | `confined` | `step_properties`, `refinements` |
| `FairRefineStatementV11.Claim` | `fair`; `refinements` | `step_properties`, `temporal` |
| `BehaviorStatementV11.Claim` | `behavior` | `step_properties`, `refinements` |
| `ComposeStatementV11.Claim` | `handlers` or `generics` | `step_properties`, `refinements` |
| `ComposeStatementV11.ImportClaim` | `imports` | `handlers`, `generics`, `step_properties`, `refinements` |
| `PlacedBehaviorStatementV11.Claim` | `behavior`; `handlers`, `generics` or `imports` | `step_properties`, `refinements` |
| `OrbitStatementV11.Claim` | `symmetry` | |
| `RankingStatementV11.Claim` | `ranking` | |

The proposal and audit use `Statement.shape` in [Report.lean](Report.lean). Rust's `Statement::shape` and the Python corpus judge
are tested against the [dispatch contract](../review_v11/contract.json). CI compares its shapes and obligations with
[the compiled gate](../review_v11/Index.lean). The contract carries no file hashes.

A receipt must match the request and name a known statement. The CLI walks that statement's imports and checks their paths,
module groups and source hashes against its committed [manifest](../statement_v11/). An omitted expectation also requires
the complete closure of `OmissionStatementV11`. Missing, incomplete or stale pins withhold the result even after a fresh build.
`just receipt-test` exercises these refusals without Lean.

For review, `just index BUILD` in [review_v11](../review_v11/justfile) checks all manifests against a compiled CLI library and
generates an unsigned, inactive `index.json`. The [review workflow](../../../../../.github/workflows/review-index.yml)
publishes the base and head indexes, their commit IDs and `review.diff` in the `unsigned-review-index` artifact.
It includes routes, exclusions, controls and dispatch hashes. The separate human review packet for #577 stays unchanged.

`f8`, `f16`, `f32` and `f64` have the meaning of IEEE 754 in [`V11Float`](../v11/TASKS_FLOAT.md), computed on whole numbers and with
no machine float. `==` between two floats is that of the standard. Inside another value it compares bits, so `-0.0` and `0.0`
are two states and NaN is one. Every operator, method and constructor of the language has a rule, and floats may be elements
of sets and keys of maps, in the order of `totalOrder`. `f8` has no infinity. A float crosses from the engine to Lean as `[width, bits]`, in a trace and in a state set.
`spock check --json` writes a number or a string, which has lost bits, so its report is no hint for a model with floats.

A model that sets only constants, types and `assumptions` has no states, so nothing about it is safe or unsafe. Its result
has a shape of its own, without `scope`, `states` and `engine`:

```json
{"status": "assumptions-refuted", "semantics": "v1.1", "assumptions": [{"position": 3, "index": 0, "name": "yes"}, {"position": 3, "index": 1, "name": "no"}], "omitted": [["expect", 4]], "failure": {"false": 1}}
```

`failure` is `{"false": i}` or `{"undefined": i}`, with the place in `assumptions`. The ones before it are true, and
nothing is said about the ones after it. `expect` is an omission that needs consent, whatever it expects.
The engine evaluates the same list in the same order. If it says anything else, the result is unverified.
[TASKS_W13C.md](TASKS_W13C.md) has the details of all four.

`semantics` names the Lean definitions that the theorem is stated in:

| Semantics | Statement | Used for |
| --- | --- | --- |
| `v1.1` | [`SourceStatementV11.Claim`](../statement_v11/README.md) | Every replay and every symbolic proof, with or without `constraints` |
| `v1.1` | [`StepStatementV11.Claim`](../statement_v11/README.md) | The same for a claim that covers step properties. It names them |
| `v1.1` | [`RefineStatementV11.Claim`](../v11/TASKS_REFINE.md) | Every replay of a model with `refines`. It names each request with its standing |
| `v1.1` | [`TemporalStatementV11.Claim`](../statement_v11/README.md) | A claim that decides a temporal property. It names each entry with its standing |
| `v1.1` | [`PastStatementV11.Claim`](../statement_v11/README.md) | A claim that decides a property of the past or a deadline. It names each with what it asks |
| `v1.1` | [`ProgressStatementV11.Claim`](../statement_v11/ProgressStatementV11.lean) | Safety and every property under the source fairness, by induction |
| `v1.1` | [`BranchStatementV11.Claim`](../statement_v11/README.md) | The same for one of branching time, with those of the past and the older ones beside it |
| `v1.1` | [`ProbStatementV11.Claim`](../statement_v11/README.md) | A claim that decides a property about chances, for all positive weights. Always finite, and no other kind is beside it |
| `v1.1` | [`ConfinedStatementV11.Claim`](../statement_v11/README.md) | A claim that decides a temporal property of a model with constraints. Always finite. It names each with what its parts are about |
| `v1.1` | [`FairRefineStatementV11.Claim`](../v11/TASKS_FAIR_REFINE.md) | A claim that decides a request whose spec states a fairness. It names every clause |
| `v1.1` | [`ComposeStatementV11.Claim`](../v11/TASKS_COMPOSE.md) | A model that binds effects, or a source with generic functions. It names each binding and what is idle |
| `v1.1` | `ComposeStatementV11.ImportClaim` | The same for effects, handlers or generic functions of other files. It names the origin of each |
| `v1.1` | [`BehaviorStatementV11.Claim`](../v11/TASKS_BEHAVIOR.md) | A model whose fairness has binders or watches a view. One reading of it for the properties and the requests |
| `v1.1` | `PlacedBehaviorStatementV11.Claim` | The same for a model with a normal form of its own: handlers, generic functions or imports |
| `v1.1` | [`OrbitStatementV11.Claim`](../v11/TASKS_ORBIT.md) | A model with a symmetry that a proof by orbits covers. It names the symmetry |
| `v1.1` | `RankingStatementV11.Claim` | One ranking and its property. Always projected |
| `v1.1` | [`AssumeStatementV11.Claim`](../v11/TASKS_ASSUME.md) | A model without states. It names each assumption |

It names the omitted settings, the constraints and the open refinements, so
the theorem itself says what the JSON says. No other value is accepted. The
v1.0.1 claims of earlier versions are gone, with the rules that proved them.

## No verdict against the engine

Lean accepts a few programs that the Rust engine refuses, such as a struct
pattern in a `let` or a match guard in an action, each without its feature. A
verdict there would certify a model that `spock check` rejects. So the CLI
first loads the model as the ordinary check does and lets the engine compile
it, with a budget of one state. If the
engine cannot check the model, the result is
unverified with the reason `engine refused: ...`, and Lean does not start.
Its reading of the model must also agree with Lean's on whether there are
constraints.

Then the engine looks for a counterexample to state safety, to a listed step
property or to a refinement of a spec without fairness. Its search budget is the
larger of 131,072 distinct states and the requested limit plus one, saturating at
the largest engine count. The extra state lets it distinguish an exact fit from
an oversized closure. An unfinished search exports no closure.
It is asked about the temporal properties apart from that, as described [below](#temporal-properties). The front end turns a
refinement into a property, a step property and a check of each image. The binary finds
those by the indices that `spock_types` hands over, never by their names. If it finds none and the model has no more states than [a replay may hold](#how-a-job-runs), the same
search hands over every reachable state. For that it leaves out the model's
symmetry and view, which would thin the set. If the budget then runs out, a
second search with both looks for a counterexample only. For a model with
constraints the set has the states that they admit, and says that it is
`constrained`. Lean ignores a set whose flag disagrees with the source.

If the search hits its state budget and no retry finishes, Lean still attempts one
[symbolic proof](#symbolic-proofs). Whenever the engine has no answer about
state safety, the CLI marks any resulting proof or refutation with
`"engine_comparison": "not-compared"` inside `result`. This includes other
inconclusive searches. The label follows the final search for the refinements
the claim covers. A completed search can exceed the replay limit and still
give an answer.

An inconclusive search neither supports nor contradicts the Lean conclusion,
so the status and exit code stay the same. The label describes the CLI's comparison only.
It is outside the proof receipt. Running `check.py` directly performs no such
comparison and produces no label.

The answer has two uses, and neither is evidence:

* A trace or a state set goes to Lean as a proposal. The engine's verdict is
  not read. The kernel recomputes every step of a trace, and every successor
  of every state in a set. If a proposal does not prove, it is dropped, and
  Lean searches as if there were none.
* If the engine finds a violation and Lean proves safety, or the other way
  round, the result is unverified with the reason `engine disagrees: ...`.
  This happens for no model in the corpus. If Lean leaves a refinement open that the engine
  checked, the engine is asked again about the others, so that both speak of the same ones.

One v1.0.1 outcome is lost to the first rule. `order_pipeline::unchecked_discount`
was refuted before, although the ordinary check always refused that file.

## How a job runs

The trusted checkout supplies Python 3, elan's selected Lean toolchain,
templates and Rust parsing. The theorem starts at the decoded source graph.
The first invocation builds the shared modules, up to four at a time, under
`~/.cache/spock-source/`. The cache key includes the checkout path and the
names and contents of the Lean library sources. After those sources change,
the next check builds a separate library. Earlier versions remain available
to running checks and to a checkout that returns to those sources.
Each run compares the compiler, source and entire library inventory against
the local unsigned manifest.
If two checks build the library at once, both validate the first published
copy against that same inventory before using it.
A changed compiler or damaged cache entry still stops the check. Remove the
affected entry to rebuild it. This assumes a trusted local account and manifest.

Each job creates a fresh private directory. [Propose](Propose.lean) runs
[Select](Select.lean), which is untrusted and picks one path:

1. A supplied hint is replayed. Nothing is searched.
2. A job for a proposal of the [proof by induction](#symbolic-proofs) takes only that proposal. Lean
   searches nothing and lists no start.
3. A trace from the engine is replayed.
4. A state set from the engine is replayed, with or without constraints. Lean
   does not search.
5. Otherwise v1.1 searches breadth first and proposes a closure or a trace.

If the reachable set exceeds the limit below and neither a counterexample nor a symbolic proof checks,
the result is unverified. The reason is that of
the attempt, and it ends with the limit and the option that raises it. A model that gets none has `limit: state count, without an attempt by induction: ` and why: there is no rule for
its handlers, generic functions or imports, it combines step constraints with refinement or rankings, or the engine did not find it too large. If the proposer
was tried, its reason follows.

Finite search and replay default to 10,000 distinct states, with or without
constraints. Automatic standalone fairness on a plain state model can also
use a complete closure from the existing 131,072-state counterexample search.
One state detects overflow, leaving 131,071 for replay. This requires no
properties, step properties, refinements, constraints, symmetry, view,
inductive predicates, hidden actions or external hint. The time and memory
limits still apply. An explicit limit always overrides this default.

`--experimental-source-limit` accepts any positive count that fits
the platform. Rust exports a complete closure up to and including that count.
Python forwards the count unchanged to Lean. Lean uses it for search and
allows an already supplied certificate up to the larger of that count and
10,000. A lower request therefore limits search while keeping the usual
allowance for supplied evidence. The kernel still checks
every state. A partial closure cannot prove safety. A counterexample trace
needs no closure. The trace reader accepts Spock's fixed-width integers
as a declared type and an exact decimal string, including values above
the signed 64-bit range. The kernel checks the start, each transition and
the reported failure against the source.

For a failure at one of more than 10,000 initial states in a plain state
check, the loader can divide the first choice of `init` into pieces. The
kernel checks that every piece completes without fault, that the pieces
cover the choice in order and that the indicated piece produces the start.
It can then check the failure without embedding the full set of starts
in the proof. A single expensive choice may still exhaust resources.
The `fixed_trace` group of `just exercise-some` compares faults and
violations with Spock and tries a wrong piece, a changed start and a
missing transition.

What to expect of the replay alone, on a hosted runner with 4 cores and 16 GB:

| States | Measured |
| --- | --- |
| 2,243 (`ddmin::ddmin_protocol`) | 2 minutes |
| 6,376 (`braf::braf`) | 29 minutes |
| 10,872 (`history_read_index::flat`) | 3 minutes |
| 43,348 (`stale_shrink::patient_waits_twice`) | 13 minutes |
| 90,882 (`dijkstra_mutex::three`) | 29 minutes, and 14.3 GB in use on the machine |

The states alone do not tell the time: a state of `braf` costs 1.08 CPU seconds and one of `history_read_index` 0.07.
A run stops by default at 10 minutes or 8 GB ([Limits of a run](#limits-of-a-run)), so a model like `braf` needs a higher limit as well.
Stopping the command is safe at any time.

The evidence, the scope, the outcome and the number of states decide how the
kernel proves an outcome, and the audit requires the theorem that belongs to it:

| Outcome | Theorem | How |
| --- | --- | --- |
| Closure of more than 32 states | `F0.V11.Fast.safe` | [`V11Fast`](../v11_cert/README.md): a hint names the place of each successor in the table |
| The same within constraints | `F0.V11.FastC.safe` | [`V11FastC`](../v11_cert/README.md): slot 0 says that a constraint stops the step |
| Trace of more than one state | `F0.V11.replayed` | [`V11Span`](../v11_cert/README.md): spans of consecutive steps, joined end to end |
| The same within constraints | `F0.V11.replayedC` | The same spans, and the constraints admit every state of the trace |
| Any other closure or trace | `closed_safe`, `closedC` or `broken_sound` | A search tree, or the trace in one piece |
| Any closure, with step properties | Also `safeS` or `safeSC` | [`V11StepFast`](../v11_cert/README.md): the same table, and every step out of its states |
| Any closure of a model with `refines` | Also `safeR` | [`V11RefineFast`](../v11_cert/README.md): the same table, every raw start, every state and every raw step out of one |
| Trace that ends where a refinement fails | `F0.V11.violationR` | [`V11RefineCert`](../v11/TASKS_REFINE.md): the trace in one piece, in `map.json` |
| Any closure, with temporal properties that hold | Also `holdsT_each`, once for each | [`V11TemporalSplit`](../v11/TASKS_TEMPORAL.md): at each state of the same table, a fair behavior goes on, and no arc of the product with the property breaks the proof that it has no fair run. For expanded fairness, `checkedPropertyB` checks ordinary products with `propertyB`, every conjunct from every state with `sat_suffixes`, or layered rows with `judged_each` |
| Lasso on which a property fails | `F0.V11.violationT` | [`V11TemporalCert`](../v11/TASKS_TEMPORAL.md): the whole behavior in one piece, in `lasso.json` |
| Any closure, with properties of the past or deadlines that hold | Also `holdsP_in`, once for each | [`V11PastCert`](../v11_past/README.md): on the same table, every history of each state, or how many changes are left before the goal, in `past.json` |
| Lasso on which one of those fails | `F0.V11.violationP` | The same file: the behavior and the place, in `miss.json` |
| Any closure, with properties of branching time that hold | Also `holdsW_in`, once for each | [`V11BranchCert`](../v11_branch/README.md): on the same table, a number for each state from which an operator reaches its goal, in `branch.json` |
| Closure on which one of those fails | `F0.V11.violationW_in` | The same file: the numbers, and the start, path or run that shows it |
| Any closure, with properties about chances that hold | Also `holdsD_in`, once for each | [`V11ProbCert`](../v11_prob/README.md): on the same table, a number for each state from which a draw can get nearer to the goal and one for each way to a state without, in `odds.json` |
| Closure on which one of those fails | `F0.V11.violationD_in` | The same file: the numbers, and the start |
| Closure within constraints, with properties that hold | Also `holdsQ`, once for each | [`V11ConfinedCert`](../v11_confined/README.md): on the same table, a way to a fair loop from each state and a product for each part about behaviors, in `confined.json` |
| Trace on which one of those fails | `F0.V11.violationQ` | The same file: the trace in one piece, in `exit.json` |
| Lasso on which one of those fails | `F0.V11.lassoQ` | The same file: the whole behavior, in `round.json` |
| Closure on which fair requests hold | `F0.V11.holdsF`, once for each | [`V11FairRefineCert`](../v11/TASKS_FAIR_REFINE.md): always a search tree. Every request is safe on it first, and then no fair run avoids a clause, in `fair.json` |
| Lasso on which a clause of the spec fails | `F0.V11.violationF` | The same file: the whole behavior and the clause, in `clause.json` |
| Trace that ends where a fair request fails | `F0.V11.unsafeF` | The same file: the trace in one piece, in `map.json` |
| Trace whose last step fails | `F0.V11.violationS` | [`V11StepCert`](../v11/TASKS.md): the trace in one piece, in `edge.json` instead of `cert.json` |
| No states at all | `F0.V11.Sym.safe` | [`SymInduct`](../v11_sym/README.md): an invariant over symbolic states |
| The same with step properties | Also `F0.V11.Sym.safeS` | [`SymEdge`](../v11_sym/README.md): every step out of the invariant, on the table that the loader links for the properties |

| The same with refinements | `F0.V11.Sym.safeR` or `safeSR` | [`SymRefine`](../v11_sym/README.md): every start, state and step of the invariant through each map |

All of them end in `SourceStatementV11.Claim`, in `StepStatementV11.Claim` if step properties are covered, or in
`RefineStatementV11.Claim` if a replayed model has `refines`. If a temporal property is decided it is
`TemporalStatementV11.Claim`, if one of them is about the past or a deadline `PastStatementV11.Claim`, if one is
about branching time `BranchStatementV11.Claim`, if one is about chances `ProbStatementV11.Claim`, if the model has constraints `ConfinedStatementV11.Claim`, and if a fair request is,
`FairRefineStatementV11.Claim`. A model that is read by way of a
normal form ends in `ComposeStatementV11.Claim`, whatever it asks. The threshold of 32 is
measured. Below it both ways cost the same. At 129 states slots took 22 CPU
seconds and 0.8 GB against 26 seconds and 5.3 GB.

* [Subject](Subject.lean) quotes the graph, model, scope and elaborated
  program with its constraints as literals. The kernel checks that they are
  what v1.1 reads. For a closure split into several slices with an explicit
  `step_properties` list, `Subject` proves the state reader's result first.
  `Bound` uses that equality when it checks the table linked with the step
  predicates. Both reads of the initializer remain kernel checked. See the
  `step_binding` group of `just exercise-some`.
  For a search tree, `closureTable` reads `cert.json` once and names each
  subtree and intervening root at the chosen depth. `behaviorProofs` reads
  `temporal.json` once for the suffix proofs. Consecutive properties can
  share a literal for their fair paths only if the entire maps match.
  Each proof still comes from its own source occurrence and has to pass
  at every state. The `fair_response_quotient` group checks both bindings.
* `Verify` holds the final theorem. `check.py` writes it for a replay, and
  divides large jobs into modules that are proved at the same time. A closure
  by slot becomes up to 1,024 slices and a trace up to 12 spans, with at most
  12 processes at once. Up to four unconstrained slices from one slot writer
  share an import of the table. The kernel checks each slice separately.
  If a module hits a resource limit, the driver splits it at a slice boundary
  and `Verify` imports both halves. A proof failure still stops replay.
  A search tree becomes up to 64 subtrees, four at a
  time, because each needs more memory. With suffix proofs each subtree
  checks closure, step properties, refinement maps and temporal products
  together. Products take the shared temporal context directly so the kernel
  can reuse the successors and fairness marks for the same state and step.
  `EachState.atIndex` extracts closure, steps and refinement.
  `provesBehavior_of_each` extracts each suffix proof for the same tree.
  `Slots` modules write the hints for the slices and are not imported.
  No proof imports a search, the module that writes hints or the reader of
  engine traces.
* [Audit](Audit.lean) uses [Release](Release.lean) to re-read the inputs,
  restate the claim from them and check the theorem against it. It rebuilds
  the result packet, and excludes legacy imports, search and hint dependencies
  and nonstandard axioms. A symbolic proof must also not depend on finite closure
  or replay. Only a successful audit with matching inputs and packet can
  release a conclusion.

### Limits of a run

A run stops after 10 minutes of elapsed time, or when all its processes together hold 8 GB, whichever comes first. It is then
unverified, whatever it had found by then, also if a narrower proof had passed:

```text
not proven: the run reached its limit of 600 seconds (--experimental-source-seconds raises it)
not proven: the run reached its limit of 8192 MB of memory (--experimental-source-memory raises it)
```

`--experimental-source-seconds N` and `--experimental-source-memory SIZE` (such as `16G`) change them. These are defaults for a
user's own machine, and more time or cores can give a proof that they do not. The hosted run of the corpus asks for 7,000 seconds and
16 GB, as `HOSTED` in [corpus.py](corpus.py) says. Its CPU limits for each process and each attempt are the ones below.

- The first run of a checkout also builds the library and the writers. That took 6 minutes on 4 cores. The time does not count,
  the memory does.
- The memory is what the processes hold for themselves. Library files that Lean maps into each of them are left out. It is
  measured twice a second, so a short peak can pass.
- The Rust finite search also checks memory before growing its tables and during exploration. It uses the smaller of
  the run limit and `SPOCK_MAX_MEMORY` when set, and keeps the engine's reserve for the host. A memory stop ends the
  run as unverified, including during a recheck of a narrower claim. It cannot trigger another search in Rust or Lean.
- At most as many Lean processes start at once as have 2 GB each, which is 4 by default.
- The checker has a process group of its own. At a limit, and on Ctrl-C, the binary ends all of it and removes its files
  ([run_limits.rs](../../../../../spock/crates/spock/src/source_certificate/run_limits.rs)). If the binary itself is killed, `check.py`
  notices within a second, or before it begins, and ends all of it. An empty temporary directory can then stay.

### Limits of a process

Library modules have 45 seconds of CPU time and 4096 MiB each. The proposal,
the proof modules and the audit have 120 seconds and 8192 MiB. A symbolic proof
has 1,800 CPU seconds in all, and each program that writes a certificate for it 600 seconds and 8192 MiB. CPU time keeps a
busy host from changing a result. Twenty times as much elapsed time ends a
process that hangs. The limits are per
process, so a divided job can take much longer in total. `SPOCK_SOURCE_TIMEOUT_MS` can
reduce the timeout for individual jobs.

## Temporal properties

A model with `properties` has a second question for the engine once its states are safe. The binary asks for each property
apart, and for an answer of `holds` under fairness it also asks whether a fair behavior goes on from every state. The
answer is one word, `holds`, `fails`, `unclosed` or `unknown`, and a lasso if the engine shows one. None of it is evidence.

* `Select` attempts only what the engine has a word for. For `fails` it takes the lasso, or finds a fair behavior where the
  engine shows only the way to a bad state. For `holds` it searches for a proof that no fair run of the product stays.
* The kernel recomputes the lasso, with its closing edge and its fairness, or the arcs and marks of the product,
  state by state.
  [Release](Release.lean) reads the properties, the fairness and the standings from the source again and restates the claim.
* The binary checks the result against its own model: the digest of the request, the position and number of properties,
  the scope, every step and the closing edge of the lasso, and its own words. Anything else is unverified, with
  `stale temporal receipt`, `property drift`, `property scope drift`, `lasso drift` or `engine disagrees: ...`.
* If a product exceeds the arc limit, the experimental state-by-state checker can prove `always(f)` by
  checking `f` from every reachable state. This includes `leads_to(p, q)`, whose inner formula is
  `p ⇒ eventually(q)`. The kernel checks the starts at every state, including triggers that arise only
  later, and checks the original fairness and fair continuation obligations. The smaller product must
  fit the same limit. The `temporal_suffixes` group of `just exercise-some` exercises this path.
* For a larger closure whose only cycles are stutters, the experimental linear-time search can use a smaller
  graph. It groups states by the longest remaining path of changes and the values of the property's atoms.
  It keeps the marked transitions of every member. A proof uses the same node numbers for members of a group,
  but the kernel still checks each concrete start, successor, fairness mark and path to a fair loop. A cycle
  found only in the smaller graph cannot refute a property. The driver, binary and corpus runner all require
  finite evidence for a temporal replay. With expanded fairness the experimental selector can also use this
  search for state-based temporal properties. It separates stutters by the enabled fairness instances
  so states that enable different actions cannot create an artificial fair loop.
  Above the search threshold, the selector can prove layered properties and fair refinements
  together. It checks each occurrence separately and leaves unsupported obligations open; if the
  combined attempt fails or hits a resource limit, fallback retries fair refinements alone first and
  then temporal properties alone before dropping both.
  See the `temporal_quotient`, `layered_behavior` and `layered_behavior_temporal` groups of
  `just exercise-some`.
* For a larger closure with a fair refinement, the experimental selector looks
  for a path from every state to a fair stutter. For each target clause it
  groups states on steps that can avoid the clause. If the smaller graph
  still admits a fair cycle, it splits groups by the fairness marks reachable
  within that component. The kernel checks the map and paths, reconstructs
  each concrete marked edge in pieces and checks the proposed order under
  the existing fair refinement or behavior claim. A cycle in the smaller
  graph cannot refute the request. See `just exercise-some` group `fair_quotient`.
* With expanded fairness the selector can also try a conjunction of `leads_to(P, Q)` responses with
  state predicates. Before building a layered product, the selector skips a conjunction of
  recurrence or response formulas if its minimum arc count on even one state exceeds the
  proof budget. Other properties and fair refinements remain eligible. See `layered_budget`.
  When changes can cycle, it groups states by atom values and stutter marks alone.
  Each concrete state must have a path to a stutter where every fair action is disabled for this search
  to supply a continuation. The product checks the entire property, including every quantified instance.
  Other occurrences can remain open. See the `temporal_quotient`, `layered_behavior` and `cyclic_response`
  groups of `just exercise-some`.
* The search graph has at most 512 states. At most 1,250 product arcs go to the kernel per proof. If there is
  no proof, or it is past a limit, the job runs again without the properties. The result is then the older claim, which omits
  them all. A property is never called unverified or true because of that.

The experimental [fair progress selector](../v11_progress/auto/propose.py) can try a symbolic
proof when properties and fairness remain open. It reads the source graph with its imports.
It accepts no external hint. An engine counterexample takes precedence. The kernel checks
the safety proof and each progress obligation, then the symbolic audit checks the statement,
axioms and dependencies. The receipt binds the request, property count and fairness strengths
in source order. See `just exercise-some` group `fair_progress`.

The proof requires every step property, property and fairness clause to be covered.
Only that whole proof can return `verified-full`. A state or step constraint rules out
this route. The driver skips the search if the earlier proof reports `inductive`
or a trace declaration, or if its scope leaves anything besides properties, fairness and step
properties open. The command keeps the earlier result, including any omissions.

On the finite route the past and deadlines go the same way, first. The engine's word is about each such property alone, and it sends no lasso: `Select`
searches the states that the engine lists, at most 512 with at most 4,096 histories, for every model alike. If a property of the older
kind fails, or a fair refinement is decided, the claim is the older one and leaves these open. A failure of one leaves the others open.

Those of branching time go before both, on the same lists, with the older properties that hold in the same claim. If an older one fails
or the search finds nothing, the job goes on as if there were none.

Those about chances go before all of these, and no other kind is ever beside them. The engine's word on each only chooses what to try.

For a model whose fairness binds variables, the experimental selector can replay a failing lasso before
searching a closure or trying induction. It requires a source property at the reported position, a matching
`fails` answer and a fair loop that breaks that property. The direct path excludes rewritten sources. When a clause watches
a view, the selector also needs the engine’s state set for the closure check. See the `broad_lasso` and
`fairness_views` groups of `just exercise-some`.

The experimental behavior reader keeps every occurrence in `properties`, including repeated names. One expression
without brackets occupies index zero. A one-state function literal tests the initial state. Both the behavior
and constrained readers can expand a finite `all` or `exists` around temporal operators for each property the
older reader leaves open. The source fixes every domain and each predicate's captured values. For example,
`all i in 0..2 { eventually(fn(s: State) { s.n == i }) }` allows the two visits to happen at different times.
Empty expansions and failed domain evaluations stay open. The original property keeps one source
position and needs evidence for the whole formula.

For two-state predicates the experimental behavior reader can check conjunctions of
`always(eventually(P))`, including finite `all` expansions. It needs plain weak or strong
fairness of the model's `next`. A state with a matching change must have only matching changes.
Stutters never count, and conflicting changes prevent the check from using that state.
The constrained reader keeps its one-state restriction. See `recurring_steps` in `just exercise-some`.

For a conjunction of one-state `leads_to(p, q)` and `always(eventually(q))` formulas, including a finite
`all`, the experimental behavior checker can use one smaller product per conjunct. It checks
`p ==> eventually(q)` or `eventually(q)` from **every** reachable state. Each product uses the full
source fairness. The kernel checks a fair continuation from every state and requires every conjunct
in source order. If this suffix check is unavailable and a single product exceeds the bound, the selector
can use one ordinary product per conjunct, each checked from the initial states. This also works beside an
unsupported property, which stays open. Suffix search coalesces identical steps with identical fairness marks. Replay checks every
concrete step. All products for one property together must fit the 1,250-arc limit. Each product
search takes at most 512 input states. See `bound_properties` in `just exercise-some`.

For a conjunction of `eventually(q)` visits with one-state predicates, each visit
can happen at a different time. The experimental behavior selector tries a separate
product from the initial states for each visit when the number of states times
the number of truth vectors exceeds the arc budget. This estimates search cost.
If the separate proofs do not fit the shared budget, the selector still tries the
whole conjunction. See `eventual_visits` in `just exercise-some`.

For a one-state response the experimental selector can also group states before searching.
On closures within the search bound this fallback also applies to a conjunction
of recurring visits, even when no response is requested. Each visit supplies
its own goal. See `recurring_visits` in `just exercise-some`.
It stops at the reply predicate, then labels the remaining components by the fairness clause
a run would miss if it stayed there. States in the same class agree on the label and every atom
of the conjunct. Search includes steps from all class members and takes the union of the fairness
marks on parallel steps. A cycle in this graph cannot refute the property. For a proposed proof,
the kernel still checks every original state, step and fairness condition, including a concrete
fair continuation from each state. An unsuccessful attempt leaves the property open.
See `fair_response_quotient` in `just exercise-some`.

A weak fairness request in `properties` can be checked on the unconstrained behavior route if each changing
result disables the same action instance. The reader checks this at each state used for the proof or lasso.
For a single weak fairness request naming `next`, another reading permits consecutive changes.
It checks that there is one initial state, that a change is possible there and at each changing
successor, and that every change from those successors returns to the initial state. The property
then requires recurring visits both to the initial state and away from it. Stutters count as neither
departures nor returns. A request with a view stays open.
Only the model's `fairness` setting supplies assumptions. See `property_forms` in `just exercise-some`.

The properties of a model with constraints go the same way, before anything else about the model. For `fails` `Select` takes the lasso of
the engine, which needs no list of states, or finds a trace or a behavior among the listed states, at most 10,000. For `holds` it
searches with at most 512 states, and the same limit on arcs. Without a claim about them the job goes on as before.

## Symbolic proofs

[check.py](check.py) applies the same rules to every source.

1. A supplied trace or loop goes straight to replay. If the engine instead reports
   a failed property or fair refinement with a complete state set, Lean first
   looks for a counterexample there. A checked refutation ends the run. Otherwise
   the proposer still gets its turn and the driver keeps the finite result for comparison.
2. When the engine reports only that the state count exceeds the cap and the selected model
   has a nonempty `inductive` list, try the declared proof first. This includes a list inherited
   in the entry file. A checked result covering the list can end the check. Any remaining omissions
   still require projection consent. A module resolution error ends the check because
   both routes load the same source. Other failures leave the proposer its turn.
3. When the engine supplies a complete state set and every reported property or
   fair refinement answer is positive, try finite replay first. Only a full proof
   (including one within constraints) or a checked refutation can finish here.
4. Otherwise the [automatic proposer](../v11_sym/auto/) looks for an inductive invariant over symbolic states
   ([induction.py](induction.py), a process of its own). A proposal is proved and audited as any certificate is.
5. Unless that proof is `verified-full`, use the earlier replay result or run the
   finite route if still untried. Past the cap this route checks
   the source declarations once, if still untried and the proposer proved nothing. History is a separate case below.

The declared proof starts with the effective `constraints`, `invariants` and `inductive` predicates.
For an expanded `inductive` list it can split nested conjunctions in local methods and derive missing
bounds on integers. For example, if two balances sum to two and neither exceeds two, each must be at
least zero. Both certificate writers use the same bounds. The kernel still checks initialization,
preservation and the original assertions, including checked arithmetic. The `declared_bounds` group
of `just exercise-some` checks a transfer, a lost credit and a false assertion.

**Experimental symbolic map keys.** Before sampling, [KeyRequest](KeyRequest.lean) tries a direct action
that chooses a key, tests its map entry for equality and returns an updated record. Each enabled write must
disable its chosen key permanently. The proof covers one fixed domain with a direct initial return, full
scope, no state invariants or constraints, and deadlock checking disabled. The checker still checks faults
and declared ranges. Starting from the loaded initial state, [KeyReplay](../v11_sym/KeyReplay.lean) keeps
writes symbolic and proves by induction that each enabled pick is fresh. Once the number of distinct picks
reaches the domain size, the guard must be false for every pick.

For a single map with local transitions and a collective reset, [KeyCycles](../v11_sym/KeyCycles.lean)
instead checks an invariant about an arbitrary key. It proves that a move or reset is enabled and checks
the source step predicates on every changing edge. The command tries this rule with a step setting,
a direct initial return, no state invariants or constraints and no other omitted settings.

The writer emits the request digest and either a round count or the cycle tag in `key.json`. The kernel
checks `Keys.source_safe` or `Cycles.automatic_safe` against the quoted graph. The release audit reconstructs
the evidence, requires the corresponding induction and transition theorems and excludes finite closure.
The receipt names `SourceStatementV11.Claim` or `StepStatementV11.Claim` with proposed invariants.
The `key_replay` group of `just exercise-some` exercises the binary, including a changed import, a truncated
certificate, a false step property and a deadlock. This path has no effect on Form records.

**Experimental history induction.** When Spock reports more states than a replay may hold and independently
confirms safety and every past property, the driver can try a full proof without a state list. It requires only
past properties, no constraints, step obligations, refinement requests, hints or omitted settings.
The driver tries history induction first. If it fails and the caller accepts projections, the ordinary
proposer can still prove safety with the past properties left open.

The writer takes only the requested source graph. Lean rechecks safety and each history invariant at starts,
on stutters and on raw transitions. The receipt identifies `PastStatementV11.Claim` and proposed invariants.
Spock's bounded search still explores concrete states. Only the Lean proof dispenses with the state list.
`just exercise-some` group `history_induction` checks the driver and the corpus runner on the same receipt.
The [proof form audit](../v11_sym/SymGeneral.lean) still leaves these certificates unclassified, so they
earn no automatic coverage credit ([#837](https://github.com/vrai-lang/vrai/issues/837)).

The result is the proof by induction only if it says more than the finite one: `verified-full` before
`verified-full-constrained` before `verified-projected`, and of two with the same word the one that omits strictly less.
Where the engine shows a behavior on which a property fails, as where it shows a trace to a violation, the proposer is
not tried: a proof by induction leaves the properties out, and must not end a check that has a counterexample to one.

A refutation wins over every proof. A violation that only the proposer's sample finds concludes nothing by itself, but
a finite proof beside it is withheld as conflicting evidence. A crash, a timeout or an open end of the proposer leaves
the finite result as it is. `engine` in the result says if the claim is proved by induction or on a finite closure, and for induction
`receipt.invariants` says whose invariants it stands on: `proposed` or `declared`. The log records each attempted
route and its cost. A request that ends `unverified` after both has one reason: that of the finite route, then which route that was,
`; by the proposer: ` and why it has no proof. A route that stops with an error does not end the check: the other one
still runs, and the reason has both.

* **Source only.** The proposer reads the requested source and its imports. It can use more than the source states as
  invariants: it looks for the strengthening itself. No table lists the models, and no file has a hint, a helper model,
  a template or a setting for one of them. A request with a hint of the user's gets no proposal.
* **Extent.** The claim covers `step_properties`, `refines` or one entry of `rankings` only as far as the proposal
  says it does, and [Report](Report.lean) derives the rest from the source, for the proposal and again for the audit.
* **Bounds.** To propose, 120 CPU seconds. For the writers and the kernel together, 600 CPU seconds. 8,000 MB for each
  process. A request without a proposal pays for the attempt and then for the finite route.
* **Who gets none.** A model combining step constraints with refinement or rankings, one with a normal form (handlers, generic functions or imports),
  and whatever else the proposer does not read.

The hints, templates and settings under [`v11_sym`](../v11_sym/README.md) are fixtures for the tests of the proof
engine. The CLI never reads them, and a proof that needs one does not count as coverage. `check.Fixture` is the way in for
[exercise.py](exercise.py) and for the proposer, and no request has a field for it.

The theorem is about the graph that the binary parsed, without the candidates,
and the audit works out the claim and the eligibility from the inputs again.

* The binary searches first, as for any model. `Select` and `check.py` check the consent before a writer runs.
* The writer `SymHint` is compiled, from the C code that Lean makes of the sealed library. The first job that needs it links it with
  `cc`, beside the library in the cache, which takes minutes. It runs in a directory of its own with copies of its inputs. Only a regular file
  comes back, and nothing trusts it: a corrupted one is refused by the kernel. `RankHint` writes the ranking the same way.
* Ordinary symbolic induction leaves `sym.json`, and `rank.json` for a ranking, and there is no `cert.json`. The packet has the
  strategy `symbolic` and no states. If a job has both files, or a replay has
  none, the audit refuses it.
* [SymSubject](SymSubject.lean) has the program without its starts. The kernel
  checks it against the graph (`AroundC`).
* For ordinary symbolic induction the audit requires `Sym.safe` and the theorems that it stands on. If the claim
  covers step properties it also requires `Sym.safeS`, the binding of the second
  load and the reading of a step, and if it covers refinements `Sym.safeR` or `Sym.safeSR` with the check of every map.
  It refuses the certificate writer, and every
  closure theorem.
* A step that breaks a property leaves the result unverified, not refuted. The writer
  names the property, and only a trace refutes a model.
* For state and step safety the experimental driver uses [the existing induction rule](../v11_sym/TASKS_W15S.md)
  for step constraints. It checks safety even for an excluded target. State constraints run first,
  then step constraints on the source and target in order. No step constraint judges a start.

The certificate says where to cut the two checks into pieces. A wrong cut can
make a proof fail or run out of time, but it hides nothing: `Verify` states the
whole check, and the kernel computes whatever the pieces leave out.

If the proof fails, the finite route decides, and `no symbolic certificate: ...` or `no symbolic proof: ...` is in
the log of attempts.

## Hints

`--experimental-source-hint FILE` supplies a proposal from outside. Two
formats work, for models with and without constraints:

* A report of `spock check --json` with a trace. Only its states are read.
* A v1.1 certificate, which is a trace or a closure. The format is the one
  `Certificate.ofJson` reads in [V11Cert](../v11/V11Cert.lean):

```json
{"policy": "canonical-v11/1", "model": "two_procs", "failure": ["false", 0], "states": []}
```

`failure` is null for a closure, whose states may come in any order. A trace
lists its last state first. A trace whose last step fails has `"step": ["false", 0]`, or
`"fault"`, in place of `failure`. One that ends where a refinement fails has `"refinement": ["step", 3, 0]`, or `"start"`,
with the position and the index of the request. A certificate has at most 10,000 states, or as many as a higher
`--experimental-source-limit` asks for. A lower one does not apply to it. It is never believed: the kernel recomputes
every successor and predicate. A hint that does not check gives unverified with
`hint rejected: ...`, and no search replaces it.

## Reproduce the corpus check

Run `just corpus BINARY OUT` here with an absolute path to a feature-enabled
binary and a fresh output directory. The recipe needs Python 3.10 or newer,
elan and the checkout toolchain. It builds its own caches. The optional
third and fourth arguments set cold and remaining-corpus worker counts.
Each worker can start twelve Lean processes. Use 1 for both on a small machine.

* The [census](../census/unified/unified.tsv) supplies 294 unique file and
  model pairs. Every invocation explicitly consents to projections.
* The default cold run uses four workers, a separate empty home per model
  and a complete library rebuild, for the 47 models of the
  [review ledger](../review/outcomes.tsv). Cold refers to the CLI cache. OS
  file caches can remain warm. The warm run prebuilds the library once, then
  measures the same 47 serially. The remaining 247 use a separate warmed
  library. Timing starts before launching the CLI and ends after process
  exit. The report uses nearest-rank p50 and p95.
* The harness checks unsigned JSON and exit status and rejects diagnostics on
  stderr. Every conclusion must equal the one in the
  [v1.1 ledger](../v11/v11_coverage.tsv) or the
  [ledger of large models](../v11_cert/v11_cert_coverage.tsv) or that of the
  [symbolic proofs](../v11_sym/results.tsv): status, omitted settings,
  constraints, diagnosis and trace length. A conclusion about a model that none
  of them decides is reported as such. Those ledgers are about states. If the CLI covers
  the step properties or decides a refinement, that omission is gone, and a step or a refinement may fail where
  every state is safe. Nothing else may differ.
  Every v1.0.1 outcome must still hold unless the engine refuses the source.
* The report then asks the ordinary check of the same binary about every
  conclusion and every `engine refused` row, and requires agreement. It also
  checks the 33 pinned v1.0.1 inputs. Only the harness reads the ledgers.

The three JSONL files preserve raw results. [corpus.tsv](corpus.tsv) gives one
row per identity. A run may leave out models of the remaining corpus if
`OUT/deferred.tsv` names them, with the columns `entry` and `model`. The report
counts them as `not-run`, apart from every result. `just corpus-some` replaces the rows of a few models, and
`just corpus-compare` puts them through the same checks without a change to the file. A dash for a scope column means that no scope was available.
An empty list means that the scope was read.

Run `just exercise BINARY DUMP` with absolute paths to that binary and
`surface_ast_dump` for the controls. Only the controls use the dump helper.
The CLI parses files directly.

`just hosted <branch>` runs the groups that replay a proof by induction, and the proofs and controls of
[`v11_rank`](../v11_rank/rank.py), on GitHub's runners, each in a job of its own. `just hosted <branch> "<groups>"` runs others. A change to
the checker or the writer of [`v11_sym`](../v11_sym/README.md) needs it: that directory's own suites do not compile the CLI's library.
It is started by hand only and is no gate.

## Smoke on main

`.github/workflows/f0-smoke.yml` runs after a push to main that changes the front end, the Rust workspace or a
toolchain. It never runs for a pull request and no rule requires it. It builds the binary and runs `just smoke`
(`smoke.py`):

- `fair_refine/cases.spock arrives` is Full, with its one fair request closed.
- `wrong_step` of the same file, whose map is wrong, is refuted at a step.
- `controls/ring.spock three_steps`, with an inductive invariant stated in the source, has an induction over its step
  properties and its `refines`, and is Full. Without that invariant it is unverified.
- `spock/specs/bakery.spock two_procs` is Full. Without its invariant `iinv` it is unverified.

It checks the path, not the breadth. `just exercise` is the full attack.

## Controls

* **Engine.** A model with an action match guard, which this build leaves out,
  returns `engine refused`. The same graph passed to Lean directly does get a
  verdict, so it is the engine's refusal that withholds it.
* **Ghost fields.** `escrow_ghost::conserved_escrow` is
  `verified-full-constrained` and `leaked_fee` is refuted, with and without its
  `expect`. A deposit that records no ghost is refuted. With a budget below the
  closure the engine's states give the verdict, and so does its trace; either
  with one ghost value changed gives none. A model with `covers` is refused.
* **Engine traces.** `die_hardest::five_three_three` is past a budget of 300
  states without the engine's trace and refuted with it. A cut, skipped,
  headless, empty or shapeless trace is ignored, and what the report calls the
  outcome changes nothing. A trace altered after the proposal is rejected by
  the kernel.
* **Engine states.** With a budget below the closure, `two_phase::three_rms`
  verifies from the engine's set in any order. A set with a missing, altered,
  repeated or shapeless state is dropped, and so is an incomplete set that fits
  in one slice. The engine exports all 599 states of
  a model whose symmetry leaves fewer.
* **Constrained engine states.** Under a budget of one state a small constrained
  machine verifies from the engine's set, also reordered or with an
  unreachable state that is closed and clean. A set without one of its states,
  the set of the same machine without its constraint, and a set whose flag is
  wrong or missing are ignored.
* **Step properties.** A false and a faulting property are refuted with the right slot, also if a
  constraint excludes the target, and a state that fails comes first. An empty setting is covered. A
  property that Lean cannot judge is an omission, with consent only. If the engine finds that it
  fails, the claim is withheld. A failed refinement is no step failure, alone or beside one, though the engine
  calls it one.
* **Failing steps.** The kernel rejects another slot, a fault for a false property and a trace without its last,
  middle or first state. The audit rejects a packet that drops or renames the property, lists it as covered
  and omitted, or changes the failure or the length. It also refuses two certificates and
  the failing step of another model. The engine's traces and hints of this kind are altered in the same ways.
* **Safe steps.** A closure that is right for one model is rejected for three others with the same states whose steps
  fail. A proof about states alone is refused as a claim about steps. It passes if it lists the
  omission and has consent. `Verify` does not compile if a slice says nothing about its steps.
* **Refinements.** 33 small models have the expected outcome for each request: equal requests, a fair or an unsupported
  sibling, an excluded start or target whose image is wrong, an illegal step to a state that is known, and a
  state or a step property that fails first. Whenever a request stays open there is no result without consent. A map
  or a spec without a value gives no verdict. With a changed map, spec step or spec start the outcome changes, and
  with two maps or two specs swapped there is none.
* **Failing refinements.** The kernel rejects the sibling's index, one past the list, another position, a start for a
  step and a trace without its last, middle or first state. For two equal requests it accepts only the first index.
  The audit rejects a packet with a missing, repeated, reordered or renamed request, with an open one called closed,
  or with a scope that hides one.
* **Safe refinements.** The theorem of a model with a fair request is refused as `Full`, with both requests selected, with one
  missing, repeated or out of order, with nothing pending and for the other route. A proof about states and steps
  alone is refused for a model with requests, and so is the theorem of a model whose requests differ only in
  number or in the name of a map. `Verify` does not compile if a slice, a part or the starts say nothing about the requests.
* **Temporal properties.** The three targets have their verdicts, `recurring_windows` and `consensus::live` in full and
  `windows_missed` refuted with `expect` retained. So have the small models of `v11/controls/temporal`: a stutter, a fair
  loop, a strong and a weak clause, a property that fails beside others, one that is not closed, and every kind that stays
  open. A state, a step or a refinement that fails comes first. Whenever a property stays open there is no result without consent.
* **Forged temporal receipts.** The kernel rejects a lasso with another closing edge, without its start, with a step that the
  machine does not have, with an unfair loop or for another property, and a proof without a way, a node or its reason. The audit rejects another property, another
  fairness, a stale digest and a copy of `holdsT_each`. The binary withholds the receipt of another request, a
  lasso changed on the way, a property that is both decided and omitted, and any verdict that its engine contradicts.
* **The past and deadlines.** The five models of the corpus that hold and the six that fail have their verdicts from the binary, all
  finite. A sooner deadline, a way back before the goal, and a second way to a state without the review turn a proof into a
  refutation, and the later deadline and the closed way do the opposite. Properties of both kinds are decided in one claim.
* **Forged receipts of those.** The kernel rejects a certificate that merges two histories of one state, one with either of them alone,
  another bound, a state that is nearer to the goal than it is, and a behavior without one of its states. The audit rejects another
  bound, an older property that is left out, and the proof for another deadline. The binary withholds a result that is not
  finite, another bound, and credit for a property that a refutation leaves open.
* **Branching time.** The six models of the corpus that hold and the three that fail have their verdicts from the binary. Each operator
  has a small model where it holds and one where it fails, with the start, path or run that shows it. A way opened or closed and another
  operator change the verdict. So does the order of two operators, one inside the other, and a bound. `possibly_fair` stays open.
* **Forged receipts of those.** The kernel rejects missing or surplus numbers, a run that waits, starts elsewhere or passes the goal, and
  a failure in the form of another operator. The audit rejects another question, a count of states that is not the model's, and a missing part of a
  claim with all three kinds. The binary withholds the same, and credit for a property that is open.
* **Chances.** Three models of the corpus are full or refuted with nothing left open but `expect`, and two are refuted with the other property open. So are a
  model that was written for the engine, one for the reader, small ones with one thing that decides the answer, and one of 41 states by the other route.
  A draw that can no longer lose changes the verdict. Models that the engine refuses get none.
* **Forged receipts of those.** The kernel rejects missing or equal numbers, a trap that is none, another start, and a failure as a proof.
  The audit rejects another question, count or place, a missing part, and a proof over the search. The binary withholds the same, and
  credit for a property that is open.
* **Properties within constraints.** The 16 models of [`v11_confined`](../v11_confined/README.md) have their results from the binary: an
  excluded start, state and step that break a property, a stutter, a fair behavior that stands alone, and no result where no fair behavior
  goes on, a predicate has no value or no start is admitted. A wider constraint turns no result into a full one within it.
* **Forged receipts of those.** The kernel rejects a proof without its ways, its product, an arc or a node, the proof of the machine without
  the fairness, a trace without its exit and a behavior over it. The audit rejects another part, an open property, a claim without the
  constraint and one by the older statement. The binary withholds a result that is not finite, a changed trace or lasso, and credit that
  its engine contradicts.
* **Cap.** A model with 10,000 states verifies, with and without a constraint, a step property or a refinement. With
  10,001 it is not replayed unless the option asks for at least 10,001. The controls also check that
  `Select.certify` and the hint reader reject 100,002 states when asked for 100,001.
  Rust tests export exactly 100,001 and 131,073 states and withhold a set one state too large.
  The `large_closure` group of `just exercise-some` takes 131,073 states from the binary through Python
  and Lean selection. It stops before kernel replay.
* **Limits of a run.** A run stopped at any of several times, at 64 MB, or at 1 GB with a model whose Lean process needs more, is
  unverified and names the limit. So is one whose answer comes at the same moment. No process and no file is left, also after Ctrl-C, and no process if the binary is killed. With
  higher limits the same model is proved.
* **Slots and slices.** The kernel rejects a slot that names another state, one
  past the table, a missing or extra slot and an empty list. `Verify` does not
  compile without one of its slices, with a slice used twice or with another
  separating state.
* **Spans.** The same holds for a missing, repeated or shortened span, a step to
  another place and a trace that skips a step.
* **Constrained slots and spans.** The kernel rejects a step or a start said to be
  excluded that is not, an excluded step sent to a state of the table and a trace
  that a constraint stops. The audit refuses a search tree where slots apply.
* **Symbolic proofs.** From the binary to the release: `simple` with N = 8, also under another name and
  with other bytes, `acp_sb::three_participants` with and without
  consent, `bakery::two_procs`, and `stock_ledger` with 70,000 units by the `inductive` of its author. A model
  that has a proof only with a fixture is unverified, and so is one with a hint of the user's that fails. The kernel rejects the certificate of
  another model, one with a foreign step and one without predicates. `Verify` does
  not compile without one of its pieces. The audit refuses the writer, three closure
  theorems, a changed strategy, state count, outcome or semantics, a `cert.json`
  beside the proof, and a job without the engine's word that the model is too large.
* **Step properties past the cap.** `coffee_can::thousand_beans` has 501,500 states. The command proves
  both step properties and both temporal properties from source. The safety fixture still proves only the
  steps and states. With a property that asks for more, or a step that takes
  no bean out, the same fixture gives no proof, and the kernel rejects the real certificate for the first of these. A
  proof about the states alone does not compile as this claim. The audit refuses either claim under
  the packet of the other. It also refuses a copy of `Sym.safe` or `Sym.safeS` under another name, although the
  kernel takes it.
* **Trace and attempt.** An unsafe model is refuted from its trace, and unverified if the engine
  says only that it is too large.
* **Bounds of an attempt.** A writer that does not end, one that takes too much memory and a proof that takes too long
  are stopped. Each gives its own reason, and nothing is attempted again.
* **Defaults.** Neither the binary, `check.py` nor a Lean file of the CLI names a hint, a template or a table. The candidates are what the
  model states, in its order, and nothing is added.
* **Hint module.** The audit refuses a proof that imports `V11Hint`, whether or
  not it uses it. It also refuses a large closure that was proved without
  slots, whatever the plan says.
* **Constraints.** One small machine is refuted without its constraint and
  verified-full-constrained with it. If the constraint excludes a state that
  breaks the invariant, there is no verdict. The theorem is rejected as a
  claim with an empty or another constraint slot, as `F0.V11.Safe` and as the
  claim of v1.0.1. A packet that drops the constraint or names other semantics
  is refused.
* **Hints.** A correct closure, in any order, a correct trace and an engine
  report are accepted under a search budget of one state. A missing or altered
  state, an unsafe closure, a cut or skipped trace, a wrong diagnosis, another
  model, another policy and malformed files are all rejected.
* **Evidence.** The audit rejects a changed diagnosis or state count, a
  removed trace, a changed rule or semantics, and a transplant of the
  two-process theorem and evidence into the one-process job. A divided search
  tree is rejected without its last part or its last state.
* **Sources.** A renamed file keeps its refutation. An unfamiliar model
  verifies. Changing the write in `lost_update` from +1 to +2 refutes slot 0
  in three states. Missing consent, a float quotient, a one-state limit, a
  1 ms timeout and a changed cached module return unverified. A module that
  never ends is stopped by its CPU budget.
* **Shared names.** Eight models use one bare name for two declarations. The
  default engine finds a violation in seven. The CLI refutes two of these,
  returns unverified for five and verifies the eighth. See
  [shared names](../canonical/README.md#shared-names-v101).
* **Mutants past the cap.** `simple::eight` and three changed copies get the same attempt. With a weaker invariant or a publish that writes 0 it is
  unverified, `no symbolic ...`, and the kernel rejects the certificate of the
  unchanged source for it. With a read from the other neighbour it is the
  same ring the other way round, and it is proved like the unchanged source.
* **Gates.** On seven roots, two with step properties, the counts of `Release` equal those of the shared
  audit.

* **Handlers.** The handled files of the corpus keep their verdicts. An invariant,
  a constraint and an `expect` keep their places in the source. A changed handler changes the verdict. The
  kernel rejects the claim for another handler, another place of the binding, the normal form in place of the source,
  and the ordinary claim about either. The audit refuses a packet without the handlers or with others, and the proof for
  another handler.
* **Assumptions.** The first false or undefined assumption decides, also at the last of a million numbers, and in a quantifier
  that is proved in pieces. A wrong answer of the engine changes nothing in what Lean says. The theorem is rejected
  as each claim about states. The audit refuses another outcome, another place, and a `cert.json` beside the proof.
  A plan that calls a false assumption true, or leaves out a value of a quantifier, does not compile.
* **Generics.** Both models of `generic_pipeline` have their verdicts, and another limit or another captured value in the closure
  changes one. The kernel rejects the claim about the copies as one about the source, one that calls a used function idle, and
  the first-order form in place of the source. The audit refuses a packet with other copies, and the proof for another closure.
* **All of these at once.** 14 small models with handlers, generic functions, steps, step constraints and refinements have the
  outcome and the places of the source. The kernel rejects the places of the normal form, a handler less, another one or two at each
  other's places, and a claim without the steps or the requests.
* **Fair refinements.** 26 small models hold, fail on a lasso or on a step, or stay open, and `par_reach::mc` is verified in full. The
  kernel rejects another clause, a loop that stutters or stops early, and a proof without a way, a station, an image or a
  graph. The binary withholds a stale digest, another clause, a behavior given as a step, and a failure given as a proof.
* **One dispatch.** A model for each of the statements with a receipt here has the receipt that names it. An edited receipt, one of another request,
  one that names another statement, no receipt, and changed or missing statement pins withhold the result. So do properties or
  fair requests beside imports, handlers or generics, and a symmetry beside assumptions.
* **Forged packets.** `verified-full` for a projected claim, and a claim put under the statement of another route, are refused by the
  audit and again by the binary.
* **Certificate writers.** A writer that leaves nothing, a link or a corrupted certificate gives no conclusion. The kernel rejects a
  certificate of `barriers::six`, which its fixture gives, without its predicates, with another step and with another map.
* **Imports, behaviors, symmetries and rankings.** The models of the lanes have their verdicts from the binary, and the mutants lose them. Lean
  refuses a symmetry proof without a representative, with a lower count or without starts, and the kernel a ranking without some of its pieces or
  with another sum of inequalities. The three rankings stay projected.
* **Symbolic refinements.** `voucher_transaction::issue` is proved by induction with its request, from a fixture. The kernel rejects the proof without
  a piece of the map or without the requests, and the audit a copy of `Sym.safeR`.
* **Floats.** The three models of `fp_drift_vs_rational` have their verdicts, and NaN and the two zeros are states of their own.
  A trace or a state set with another bit, another width, another NaN, a lost sign, a number or a string is dropped, and
  the report of `spock check --json` is refused as a hint. A certificate with one other bit fails in the kernel.

No control issues a receipt.

`simple::five` is replayed, and with a limit below its 723 states it is proved by induction. `real_time_hour_clock::mc` is
refuted by its property with a lasso of two states, under any limit. Mutants lose the conclusion:

| Mutant | CLI result |
| --- | --- |
| `simple`, publication conjunct replaced by true | unverified at a limit of 512 |
| `simple`, publish writes 0 | refuted, slot 2, 2 states |
| `real_time_hour_clock`, hour 12 wraps to 0 | refuted, slot 0, 3 states |

## Measured results

[corpus.tsv](corpus.tsv) is one hosted run of all 294 identities, of `a54bf543e`
([run 51731535231](https://github.com/vrai-lang/vrai/actions/runs/51731535231)), with every Lean process held to
8,000 MB. The CLI reaches **190** conclusions automatically, and 22 more with a hint or options of
`symbolic.tsv`, written by hand for one model each. Those are
[hand-assisted](../ledger/README.md#hand-assisted-conclusions): 9 verified-full, 1 constrained and 12 projected. The counts below are of the
whole run, both together. It has no cold times, which the hosted run does not measure.

That table is gone, and the CLI now makes [one attempt](#symbolic-proofs) from the source alone, so this run is older
than the present CLI. The next baseline replaces it.

| Result | Count |
| --- | ---: |
| verified-full | 80 |
| verified-full-constrained | 3 |
| verified-projected | 70 |
| refuted | 52 |
| assumptions-checked | 7 |
| unverified | 82 |

The results of the conclusions are in [claims.jsonl](../ledger/claims.jsonl), and the [merged ledger](../ledger/README.md)
holds each to the checks of `corpus.py`. 17 of them are about sources that `v11` refuses, by statements that read more than it does.
22 are symbolic proofs. The ordinary check by the same binary agrees with 207. 19 of those agree where a setting fails
that the result lists as omitted, and 3 count fewer states because the engine reduces by symmetry. It was not asked
about the other five, which have more states than it lists.

The 82 unverified identities are 72 state limits, 5 unsupported sources, 3 engine refusals, a resource limit
(`bcast_byz::no_bcast`) and a failed step of the build of a certificate (`inner_serial::mc`). All 52 outcomes of
v1.0.1 are kept, and no verdict flipped.

### Latency

**All times here come from a busy host.** Other proof runs shared its 16 cores, and
the one minute load average was mostly above 100 and at times above 300. Compare the two sides of a pair,
not these times with those of another run or an earlier version of this file.

The comparisons of this section and the next are older than the sweep above. "This
version" is the one that introduced what is compared. The warm rows are a paired
run. For each of the 47 reviewed models the CLI at 5e0f8e4c4 and this one ran back to back, one process tree at a time, with the
order alternating. Both binaries have the optimized profile.

| Warm, paired | p50 seconds | p95 seconds | Sum seconds |
| --- | ---: | ---: | ---: |
| 5e0f8e4c4 | 6.075 | 17.449 | 375.8 |
| This version | 5.589 | 15.554 | 346.6 |

The median speedup within a pair was 1.01, so the reviewed models, which are
small, are about as fast as before. The load rose from 85 to 137 during the run. It was not
repeated on a quiet host. Two larger models were paired the same way, once each,
at a load of 143 to 165:

| Model | Version | Result | Seconds | CPU seconds |
| --- | --- | --- | ---: | ---: |
| `sliding_puzzles::klotski` | 5e0f8e4c4 | refuted | 53.3 | 23.2 |
| | This version | refuted | 21.3 | 35.9 |
| `paxos::three_acceptors` | 5e0f8e4c4 | unverified, timeout | 150.0 | 48.5 |
| | This version | verified-projected | 371.8 | 774.8 |

The trace took 2.5 times less elapsed time, but more CPU time, because it is
divided among processes. The closure has no speedup to report. The older version
limits elapsed time and gave up on the busy host.

#### Constrained closures by slot

Both constrained models of `replicated_log` have 1,363 states. The version before
slots (`e55445287`) and this one replayed the same request in turn, twice each, at a
load of 48 to 135, with a warm library:

| Model | Search tree, seconds | Slots, seconds | CPU, tree | CPU, slots |
| --- | ---: | ---: | ---: | ---: |
| `mc` | 114.3, 95.3 | 48.7, 42.8 | 268.5, 253.7 | 242.1, 253.2 |
| `stuttering` | 166.9, 88.2 | 69.5, 64.9 | 275.4, 256.8 | 264.6, 262.7 |

On average that is 2.3 and 1.9 times less elapsed time, and almost the same CPU
time. Slices need less memory than subtrees, so twelve run at once instead of
four. That is where the time goes, not into less work.

#### Symbolic proofs

One run each from the binary to the release, with a warm library, at a load of 16
to 101. Lean interpreted the certificate writer then, which took 25 of the 226 CPU
seconds of `bakery::two_procs` and 106 of the 319 of `ewd998::four`. Compiled, it
needs 2 and 8, so these rows are too high for this version:

| Model | Result | Seconds | CPU seconds |
| --- | --- | ---: | ---: |
| `stock_ledger::large` | verified-full | 4.2 | 6.0 |
| `acp_sb::ac5` | verified-projected | 7.0 | 10.4 |
| `acp_sb::decision_reached_no_fault` | verified-projected | 7.4 | 11.1 |
| `acp_sb::three_participants` | verified-projected | 12.7 | 13.7 |
| `simple::eight` | verified-full | 15.9 | 19.1 |
| `ewd998::small_live` | verified-projected | 24.7 | 77.8 |
| `chameneos::four` | verified-full | 28.3 | 51.1 |
| `ewd998::small` | verified-projected | 34.7 | 82.2 |
| `simple_regular::eight` | verified-full | 76.5 | 95.1 |
| `ewd998::four` | verified-projected | 129.0 | 319.1 |
| `bakery::two_procs` | verified-full | 134.3 | 225.6 |
| `ewd998::five` | verified-projected | 728.6 | 1242.9 |

The rules for `binary_search::five_values` made the certificate of `ewd998::five` dearer. A later run took 2,315 CPU
seconds, 975 of them for the writer, at a load near 100.

With the compiled writer `barriers::six` is verified-full within the limits that were there before. Each stage is measured apart
if `SPOCK_SOURCE_COSTS` names a file, one line for each attempt, with its route and how it ended.
For a projected proof the log's `reason` names the omitted settings and any open properties the reader reported.
For example, `properties@3[0]` means the first property of the fourth setting, using the receipt's zero-based positions.
The selector can also explain why it fell back to a narrower proof. This diagnostic is outside the evidence.
The log records the omitted settings separately so that the hosted summary can match the selected
proof even when two attempts prove the same statement with different omissions.
If an attempt is interrupted before it can return a result, the log records the interruption.
The CLI result still gives the scope of a projection and reserves refusal reasons for failures.

One run, on a host with a load near 90, took 1,670 seconds from the binary to the release:

| Stage | Processes | CPU seconds | Peak MB |
| --- | ---: | ---: | ---: |
| Proposal, 144 of them in the writer | 2 | 144.9 | 515 |
| Replay by the kernel | 82 | 674.4 | 1,502 |
| Audit | 1 | 2.1 | 619 |

#### Cold and warm in the last sweep

The run of all 294 models took 65 minutes at a load of 85 to 165. The 47 reviewed models had a
warm p50 of 4.9 seconds and a p95 of 11.1. A cold run, which builds the library
first, had a p50 of 100.0 seconds and a p95 of 206.8, with four models at a time.
Before the v1.0.1 rules and their modules were deleted it was 308.5 and 427.0, at another load.
Cold and warm results were identical for all 47.

## Experimental fair past

Add `--experimental-fair-past` to `check FILE --model NAME --experimental-source-certificate`
for one pure past safety property under nonempty action fairness. This local,
unsigned F0030 route accepts no hints, projection or expectation grading. The
same flag without source certification runs only the ordinary finite check.
The default ordinary command still refuses this fragment.

The joint command returns 0 for an audited positive and 1 for an audited
refutation. A refusal, incomplete search or missing proof returns 150.
`result.ordinary` contains the ordinary JSON report. The SHA-256 request
digest in `result.receipt` binds the graph including imports, model, budget,
property name, ordered strengths and that report. The receipt records
the inherited occurrences, fixed binder instances and checked duties.
On failure, `prefix` contains the initial states through zero-based `at`,
including repeated states. Only `lasso` adds the checked fair continuation.
The kernel checks every transition and the first failure. Action labels and
argument displays remain ordinary diagnostics. Use `just fair-past` here
for the focused build and controls.
