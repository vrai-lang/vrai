# Canonical semantics v1.1

A second, wider semantics for surface graphs, beside v1.0. It is experimental
and unsigned. It is the only v1.1 evaluator: it replaced the separate one for
state constraints, which was in `../constraints`. Here v1.0 means the current reader, v1.0.1, whose linker v1.1
asks first. No v1.0 file changes, and no v1.0 receipt or policy accepts a v1.1
certificate.

The [ledger](v11_coverage.tsv) covers all 294 identities. **201 have a
kernel-verified outcome, 48 of them Full**, up from 52 and 13 in v1.0. All 52
v1.0 outcomes are unchanged, and each has a proof that the two versions agree.

| Outcome | v1.0 Full | v1.0 Projected | v1.1 Full | v1.1 Projected |
| --- | ---: | ---: | ---: | ---: |
| Safe | 11 | 36 | 36 | 126 |
| Violation | 2 | 3 | 12 | 27 |
| Total | 13 | 39 | 48 | 153 |

20 of them are for models with constraints, one with a step constraint, and 5 rest on a trace that
the Rust engine proposed and the kernel replayed.

The three models of `fp_drift_vs_rational` were run again once the reader had floats, and their rows are replaced. The
table and the text around it are of the run before that, which refused them.

Of the other 93, 59 only load, 6 exhaust Lean's memory or stack while loading,
and 28 are refused, two of those because reading them passed the time limit.
None of these has a verdict. `barriers::six` and the two `dijkstra_mutex`
models only load: they have more states than the search visits.

The time limits are wall time, and this run shared a busy machine. 8 of the 59
that only load ran out of search time before they reached the state limit. Two modules,
the `Proof` of `voting::three_ballots` and the `States` of
`disruptor_spmc::spmc`, exceeded the 600 s proof limit. They were compiled again
with the same command and no time limit, and took 126 s and 218 s of CPU time.

Every root is audited: 201 results, 201 claims, 52 agreements and 59 loads. The
13 rows that the second linker, step constraints and `Rational` were meant for
are from a later run than the rest. No
outcome disagrees with the Rust engine. It matches 160 outright. In 31 more it
fails a property that the row's scope excludes, and in 6 it counts fewer states
because it reduces by symmetry. It refuses the last four: `escrow_ghost.spock`
for its ghost fields, and `order_pipeline.spock` for a struct pattern in a
`let`. So those four have no engine reference.

## How it works

1. `V11Elab.lean` gives a loaded model its types once and translates it to a
   small core. Everything it does not understand is refused here, by name.
2. `V11Core.lean` evaluates the core with fuel. A step is a list of
   successors, a fault, or a gap. `V11Value.lean` has the values and proves
   that their order is total, so sets and tables have one form each.
3. `V11Link.lean` joins the files of a source. The v1.0 linker decides whenever
   it can (`link_prior`), and a [second one](#the-second-linker) reads what it
   refuses.
4. `V11Admit.lean` decides which models are read, and which settings a claim
   must list as omitted. What v1.0 admits, it admits with the same plan
   (`admit_prior`).
5. `V11System.lean` defines plain safety. `Safe g m scope` says that no
   reachable state of model `m` in graph `g` fails. `Violation g m scope
   trace failure` says that this trace starts in an initial state and ends in
   this failure. `exclusive` proves that no model has both.
6. `V11Constrain.lean` reads models with constraints into the same program and
   defines `SafeC` and `ViolationC`. Without constraints they are `Safe` and
   `Violation` (`safe_plain`, `violation_plain`). It has meaning only.
7. `V11Replay.lean` checks certificates: a search tree of states that is
   closed under steps, or a trace. Its theorems turn a check that returns
   `true` into a claim. `V11ConstrainCert.lean` does the same for models with
   constraints. No statement imports either file.
8. `V11Agree.lean` relates a model's v1.0 and v1.1 meanings. `Agrees` says
   that both have the same starts, steps and failures on everything v1.0
   reaches.
9. `../statement_v11/SourceStatementV11.lean` is the one statement about a
   source. Every outcome in the ledger has a proof of its `Claim`. Of the files
   here it imports `V11Value`, `V11Core`, `V11Elab`, `V11Link`, `V11Admit`,
   `V11System` and `V11Constrain`, and `controls` fails if that list grows.
10. `V11Step.lean` judges [step properties](#step-properties), and
    `../statement_v11/StepStatementV11.lean` has the claim that covers them.
    `V11StepCert.lean` has the checks and `V11StepQuote.lean` the quoter. No
    ledger row uses these files yet.

The search (`V11Search.lean`), the reader of engine traces
(`V11Witness.lean`), the certificate reader (`V11Cert.lean`), the
quoter (`V11Quote.lean`) and the Python scripts only propose. The kernel
evaluates every check itself: there is no `native_decide`.

A model that is too large to search can still have a counterexample. `prove`
then asks the Rust engine for a trace, and the kernel replays it step by step.
The ledger's `source` column says `engine trace` for these. Nothing else in
the engine's report is used.

## The second linker

The v1.0 linker refuses some sources that the engine reads. Then `Link.resolve`
reads the graph again. It also handles the following forms.

- `?` in an imported function. The linker resolves its operand in that file
  and leaves propagation to the ordinary v1.1 reader. It recognizes the
  built-in `Result`, `Ok` and `Err` when there is no visible declaration
  of the same name.
- a tuple pattern. In a `let` or a binder its parts are names, `_` and tuples, as
  in the engine;
- a pattern inside a pattern, under named fields, `Some` or a positional
  constructor;
- one name for a spec and a model of the same file. A refinement and a `spec`
  setting mean the spec, as in the engine;
- repeated imports of a module, including from different files.
  Each use must supply parameters. Its alias is local to the importing file.
  Its types, methods, constructors and constants belong to that instance.
  A nested use with givens gets a separate child per parent. The original file
  and spans still identify the declarations. The effects flattener requires
  one instance per file;
- a bare `expect = ok`, `deadlock` or `empty_init`. It keeps the word, which
  names no declaration.

A bare constructor is read by the type its position expects. Unlike the v1.0
linker, this one follows that type into:

- a tuple, a `require let` and the argument of `push` on a sequence, which
  `tlcmc::graph_7` needs;
- the arguments of a constructor, as in `Req(Rd { adr })`;
- the elements of a set or list comprehension, as in `{Rd { adr } for adr: Adr}`,
  and both sides of `|`, `&`, `-` and `++`;
- the `elements()` of a sequence.

Both `write_through_cache` models need the last three. A free function's
signature also determines the type of each positional argument and the
result type used on the left of an equality. Imported signatures follow
the type arguments of their own instance. A hint only picks among
constructors of one name: the loader checks all types again, and refuses a
constructor of another type.

If the linker does not know the type, the constructor must be the only one of its
name and visible. A name that several types share is refused, as in v1.0. So
these still need a full path: an argument of a constructor that
is itself written with its type (`Note::One(Black)`), an element of a list
literal, the left side of `==` or `in`, and anything under a local that hides the
constructor. `controls/nested.spock` and its edits in `controls.py` hold these
cases.

Two models also need the v1.1 admission rules. `ewd998_chan::trace` gives a
log decoder for trace checking. `internal_memory::live` asks for fairness in
its property list. Admission preserves both property positions even when the
temporal reader leaves them open.

One decision gives the program and the refinement targets, so both come from the
same linker. `just links` runs the two linkers on the corpus. On the 156 models
where the v1.0 linker gives a result, the second gives the same one, with the
same refinement requests. Another 125 models are single files that v1.0 does not
link at all. The second linker reads 27 of those, and keeps every declaration as
it is written.

## State constraints

A constraint cuts the search, and it must not hide a failure. `SafeC` with
constraints asks for all of these:

- Some initial state is admitted.
- Every excluded initial state, and every excluded successor of an admitted
  state, still satisfies the invariants.
- Every admitted reachable state is clean. Deadlock is judged on the raw
  successors: a state whose successors are all excluded is no deadlock, and a
  state without successors is one.
- A constraint that faults or meets a gap admits nothing and excludes nothing,
  so there is no verdict.

`ViolationC` asks for a trace whose states the constraints all admit. The
engine also reports an excluded state that breaks an invariant. Here such a
model has neither verdict, which withholds a real counterexample. The search
prints `hidden` for it.

### Step constraints

A step constraint `fn(self, State) -> Bool` judges a step, with `self` as its
source. A model may set `constraints`, `step_constraints` or both, in either
order, and each at most once. An empty list is refused, because a claim could
not name it. A list keeps its order and its repeated entries, and a claim names
each entry by its setting and the position of that setting.

- `Context.lets` asks the state constraints about the target first. If one is
  false, no step constraint is evaluated. A start is no step, so only state
  constraints judge it.
- The rules above then hold step by step. A step that is stopped must lead to a
  state that satisfies the invariants, even if another step reaches that state.
  A step constraint that faults on one of them leaves the model without a
  verdict (`unjudged_step`).
- A closed set of states does not say how each was reached. So the check and
  the search judge every step again when there are step constraints, and look
  a known target up at once only when there are none.
- `Context.constraints` has all constraints in source order. `attached` proves
  that they are those of the source, and that each runs the function its entry
  names. With no step constraints, `Context.stepless` gives back the meaning
  for state constraints alone.

Rust skips a successor equal to its source before it asks the step constraints.
Here every step is judged, so one that faults on such a step gives no verdict.

## Step properties

A step property `fn(self, State) -> Bool` must hold of every step that changes
the state, with `self` as its source. It is an obligation and never a filter.
`SafeS` is `SafeC` and all of these steps, and `ViolationS` is a trace whose last
step fails. Neither changes what `SafeC` or `ViolationC` mean.

- Every step from an admitted reachable state is judged, also one to a state that
  a constraint excludes or that another step reached first.
- A step from a state to itself satisfies every property. None is evaluated.
- The first property in the list that does not hold is reported, as
  `stepPropertyFalse` or `stepPropertyFault` with its place in the list. These
  places are not the slots of a state failure.
- The constraints and the invariants of the target come first. If a constraint
  faults, or the target breaks an invariant, there is no step violation.
- The constraints admit the trace up to the source of the last step. They need
  not admit its target.
- A gap in any property of the list leaves the step without a verdict, even after
  one that is false. The engine would report the false one.
- The engine asks about one successor at a time, and here `next` gives all of
  them first. So if `next` faults after a successor whose step fails, the engine
  reports the property, and here the state fails.

[TASKS.md](TASKS.md) has the types and theorems that other lanes use.

## Terminal states

`terminal` names a predicate for states where stopping is no failure. It means
what it means in the Rust engine:

- It is asked last, and only of a state that has no successors and no other
  failure. If it holds, that state is no deadlock.
- An invariant that fails at a terminal state is still a violation
  (`terminal_hides`).
- It stops no step. A state where it holds keeps its successors, and they are
  checked too (`terminal_steps`).
- If the predicate faults, that is a violation, reported as a fault of the
  slot after the last invariant.

It is a part of the model, like `deadlock`, so it is no omission and does not
make a claim Projected. As in Rust, `terminal` with `deadlock = false` is
refused.

## Settings that are not read

v1.0 validates the shape of a setting even when no claim covers it. v1.1 does
not read these at all, and lists each in the scope:

- `fairness` and `rankings`, which only liveness uses, and the trace settings
  `hidden`, `inputs`, `environment` and the path in `log`;
- an empty list for any setting that the scope excludes, as in
  `step_properties = []`.

So a claim says nothing about them, not even that they are well formed. The claim
of `StepStatementV11` does name an empty `step_properties`, with its position.

## What v1.1 adds

- Set comprehensions, and binders over finite types, sets, ranges and
  subsets.
- Collection callbacks on sequences and sets (`map`, `flat_map`, `filter`,
  `count`, `any`, `all`), sequence `find` and the existing specialized `fold`.
  Map `filter`, `any` and `all` pass the key first, then its value. Map
  `map_values` passes only the value. A sequence keeps order and duplicates.
  `find` and the quantifiers stop as soon as the result is determined.
- State patterns in temporal predicates. The reader binds the arguments
  first, then destructures them as in a `let`. This applies to two-state
  predicates too. [The experimental controls](controls/predicates/justfile)
  compare with Spock and include an edge leaving a constraint.
- `require let`, grouped alternatives, guards, and patterns on named and
  positional payloads.
- Methods chosen by the receiver's type, on model types and collections.
- `one_of`, `enabled`, `maps`, free actions and actions that return through a `let`.
- `Option` and `Result`, with `?` on the first operand evaluated in a top-level
  `let` or return expression. This includes `Ok(read(n)? + 1)`, `read(n)?.field`,
  `read(n)?.1`, `read(n)?[i]` and `read(n)?.push(x)`. A right operand
  under `&&`, `||` or `==>` can contain `?`, as in
  `Some(ready && read()? > 0)`. For eager binary operators such as
  `+`, the reader evaluates computed left operands before the right-hand `?`.
  This order also applies to `xs[i()?]`, `lo..=hi()?` and positional arguments
  such as `f(a(), b()?)` and `xs().push(read(n)?)`.
  Earlier `Ok` and `Err` arguments keep the parameter type while their
  payloads are evaluated in order.
  Tuple, sequence and set elements follow source order. Each map key
  precedes its value, and a failure skips every remaining entry.
  In `Ok(first(n)? + second(n)?)`, only a successful first call reaches the second.
  In `f(g(n)?)?`, only success in `g` reaches `f`. A nested `read(n)??`
  propagates failure from either layer.
  In a callback with a declared `Option` or `Result` return type, the same
  forms of `?` return from the callback alone.
- The methods of `Option` (`is_some`, `is_none`, `unwrap_or`, `map`, `and_then`,
  `filter`) and `Result` (`is_ok`, `is_err`, `unwrap_or`, `map`, `map_err`,
  `and_then`), each as a match on the receiver. A callback is `fn(x) { .. }` or the
  name of a function, and runs only for the payload it is about. The reader type checks
  the default of `unwrap_or` in the caller's scope. Only `None` and `Err`
  evaluate it. [controls/library](controls/library/library.tsv) lists every
  method of the library with whether it is read.
- `Char` as a Unicode scalar and `String` as constructor zero with one field per scalar. Indexing,
  slicing and `len` count scalars. `bytes`, `byte_len` and `len_utf8` use
  UTF-8. String comparisons use the first differing scalar, then length
  when one is a prefix. Sets and map keys use the same string order.
- `f16`, `f32` and `f64` by IEEE 754, with literals, `+`, `-`, `*`, negation,
  comparisons, `is_nan`, `is_infinite`, `is_finite`, `nan()`, `inf()` and
  `neg_inf()`. See [TASKS_FLOAT.md](TASKS_FLOAT.md). `==` is the standard's
  between two floats, and equality of bits inside any other value.
- Tables whose key is a tuple of all binders, as in
  `{ (a, b) -> v for a: A, b: B }`.
- `saturating_add`, `saturating_sub` and `saturating_mul` on fixed widths.
- A local `Char` alias can coexist with character and string literals and
  patterns. The alias owns the name in annotations and qualified calls. A
  character or string pattern on a value of the alias is a type error.
  Specialization refuses to write an annotation that would rebind a character to the alias.
- A source may declare its own `Ok` or `Err`. The reader refuses a built-in
  `Result` beside those constructors.
- A source's own struct `Rational` alongside built-in rational values. The
  struct has structural equality. Built-in conversions still reduce fractions.
  Specialization refuses to write a built-in type annotation that would
  resolve to the struct.
- `test` items beside the models of a single file. They tell a driver how to run
  a model, so no model reads them. The plan and the claim keep the graph with
  its tests. In a source of several files both linkers still refuse them.
- Ghost fields `#x`, and struct patterns that take them apart.
- Refinement maps are elaborated at load, so a map without a meaning refuses
  the model. The refinement itself is still pending and stays in the scope.

## Scope

Full means that the model asks for nothing beyond what the theorem says.
Projected means that the ledger's `exclusions` column lists settings that are
not checked, such as fairness, temporal properties or a refinement. `expect`
is one of them: it never selects a verdict. The scope is part of the claim,
and it is the scope that v1.0 computes. State constraints do not make a model
Projected. The claim lists them beside the scope, in the ledger's
`constraints` column.

`loaded` is not a verdict. It says that the model has a meaning and this many
initial states, and that the search passed 9000 states or its time limit. That is
the limit the ledger was made with. `prove.py` now stops at 2000 states, the cap
on every closure that is replayed state by state. 29 safe rows of the ledger are
over it. They stay, and are not proved again.
`resource` says that Lean ran out of memory, stack or time.

## Limits

- No limit here is below the engine's. A range has any length, and a quantifier goes over the subsets of 54 elements and
  over 2^55 - 1 tables. A binder over a type has at most 2^24 values, and 20 elements of a `Set`. Evaluation has fuel
  2^40, and an expression may nest 12,000 deep. Past any of them the result is a gap or a refusal, which supports no claim.
  What ends a proof is its time and memory: the kernel takes 2 to 6 GB for a set of about 8,000 elements.
- Until December 2026 the limits were 4,096 elements, 12 elements of a `Set` or keys of a `Map`, fuel 1,024,
  256 nested expressions and 24 nested types.
  `V11Limits` proves that a claim made under them on the evaluator still holds (`safe_raised`, `violation_raised`).
  A binder over `Map<K, V>` then left out the maps without some of the keys. Now it has them, as in the engine.
- Action constraints are refused.
- Generic functions, binders over tables and `mod`-level declarations of
  simulation models are refused.
- A float quotient or remainder, any other float method, a conversion and `f8` are refused.
- There is no symmetry reduction. The state count is that of the full graph.
- Agreement with v1.0 is proved model by model. There is no theorem that
  covers every graph.
- That the evaluator means what the Rust engine does is tested, not proved.
- v1.1 accepts a few programs that the Rust engine refuses, such as a struct
  pattern in a `let`, ghost fields, or a malformed `fairness`.
- A declaration may not take a built-in name, such as `one_of` or `Result`,
  except `Ok`, `Char` and `Rational` as described above.

## Checks

The recipes take absolute paths. Lean is stock 4.37.0. No recipe writes to
the repository.

```sh
just build BUILD LEAN                      # the modules, warnings as errors
just controls BUILD OUT LEAN DUMP          # negative controls
just links BUILD OUT LEAN DUMP             # the two linkers on the corpus
just prove BUILD OUT LEAN DUMP SPOCK       # all 294 identities, 8 jobs
just prove-some BUILD OUT LEAN DUMP SPOCK fifo::three_messages lock_hs::two_procs
just differential v11_coverage.tsv SPOCK   # ledger against the Rust engine
just edges BUILD OUT LEAN DUMP SPOCK       # small models against the engine
just -f controls/library/justfile controls BUILD OUT LEAN DUMP SPOCK   # the methods of the library
just pins                                  # nothing pinned or frozen changed
just p1 BUILD                              # the files a claim rests on, against p1.json
just manifest OUT                          # hashes of a run
```

`prove` exits with an error if a proof is rejected, or if any v1.0 outcome
changes or lacks its agreement proof. Each root passes `V11Audit.lean`: only
`propext`, `Classical.choice` and `Quot.sound`, no legacy or search constant
or import, and a real dependency on the v1.1 reader.

`controls` breaks one thing at a time in a model that the same run proves or
loads unchanged. A changed source must be refused for the expected reason,
and the kernel then proves `Silent`: it has no `Safe` and no `Violation` in
any scope. A changed certificate or engine trace must fail its check or be
rejected by Lean. `V11Controls.lean` has the ways a constraint could hide a
failure: an unsatisfiable one, a bad state it excludes, a masked deadlock,
evidence borrowed from another model, and a step constraint that faults on one
of several steps to the same state. It shows that a `test` changes no program and
excuses no failure. It has the same for `terminal`: a bad
terminal state, a certificate that stops at one, and a program without the
predicate. It also shows that no claim can leave out an empty list or
`rankings`. Each is refuted by a theorem. `V11StepControls.lean` does this for
step properties: a step that stutters, one to an excluded state, two steps to one
state, the two states swapped, a wrong slot, an earlier failure on the trace, and
false, fault and gap. The changed sources with a malformed `step_properties` test
the shared validator, which refuses them first. `listing_checks` tests v1.1's own
check of the signatures.

The corpus does not reach every corner of the language. `edges` runs the
search and the Rust engine on 289 small models of overflow, division signs,
`Nat` boundaries, shadowing, imports, guards, choice, deadlock, terminal states,
constraints, omitted settings,
strings, floats and the order of values. The search reads no step property, so for
the 19 models of `controls/step_props.spock` `edges` compares the engine with a
table, and `V11StepControls.lean` proves the v1.1 side.

Earlier versions gave false `Safe` results that no corpus identity exposed.
Each of these is now a control:

- looking up `Some(-1)` among `Option<Nat>`s;
- a constant with the name of a constructor, or a function named `one_of`;
- the lowest `i64` modulo `-1`;
- a set or table whose elements or keys hold a rational inside a struct;
- `let x: Bool = one_of({1, 2})`, whose annotation was not checked;
- `let x: Int = n` for a `Nat`, which gave `x` the methods of `Int`;
- alternatives that bind one name as `Nat` and as `Int`;
- `init`, `next` or a called action that returns another type;
- a constant with the name of an imported constructor, which the shared linker
  misread before v1.0.1.
