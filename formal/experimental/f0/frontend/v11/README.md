# Canonical semantics v1.1

A second, wider semantics for surface graphs, beside v1.0. It is experimental
and unsigned. Here v1.0 means the current reader, v1.0.1, whose linker v1.1
shares. No v1.0 file changes, and no v1.0 receipt or policy accepts a v1.1
certificate.

The [ledger](v11_coverage.tsv) covers all 294 identities. **117 have a
kernel-verified outcome, 32 of them Full**, up from 52 and 13 in v1.0. All 52
v1.0 outcomes are unchanged, and each has a proof that the two versions agree.

| Outcome | v1.0 Full | v1.0 Projected | v1.1 Full | v1.1 Projected |
| --- | ---: | ---: | ---: | ---: |
| Safe | 11 | 36 | 24 | 74 |
| Violation | 2 | 3 | 8 | 11 |
| Total | 13 | 39 | 32 | 85 |

Of the other 177, 57 only load, 4 exhaust Lean's memory or stack while loading,
and 116 are refused. None of these has a verdict. `barriers::six`, the two
`dijkstra_mutex` models and the four `voucher_transaction` models only load:
they have more states than the search visits. 54 refusals are for state
constraints and terminal settings.

Every root is audited: 174 results and 52 agreements. No outcome disagrees
with the Rust engine. It matches 96 outright. In 16 more it fails a property
that the row's scope excludes, and in 3 it counts fewer states because it
reduces by symmetry. It refuses `order_pipeline.spock`, the source of the
last two, because of a struct pattern in a `let`.

## How it works

1. `V11Elab.lean` gives a loaded model its types once and translates it to a
   small core. Everything it does not understand is refused here, by name.
2. `V11Core.lean` evaluates the core with fuel. A step is a list of
   successors, a fault, or a gap. `V11Value.lean` has the values and proves
   that their order is total, so sets and tables have one form each.
3. `V11System.lean` defines the claims. `Safe g m scope` says that no
   reachable state of model `m` in graph `g` fails. `Violation g m scope
   trace failure` says that this trace starts in an initial state and ends in
   this failure. `exclusive` proves that no model has both.
4. `V11Replay.lean` checks certificates: a search tree of states that is
   closed under steps, or a trace. Its theorems turn a check that returns
   `true` into a claim.
5. `V11Agree.lean` relates a model's v1.0 and v1.1 meanings. `Agrees` says
   that both have the same starts, steps and failures on everything v1.0
   reaches.

The search (`V11Search.lean`), the certificate reader (`V11Cert.lean`), the
quoter (`V11Quote.lean`) and the Python scripts only propose. The kernel
evaluates every check itself: there is no `native_decide`.

## What v1.1 adds

- Set comprehensions, and binders over finite types, sets, ranges and
  subsets.
- `require let`, grouped alternatives, guards, and patterns on named and
  positional payloads.
- Methods chosen by the receiver's type, on model types and collections.
- `one_of`, `enabled`, `maps`, and actions that return through a `let`.
- `Result`, with `let p = e?;` as a statement at the top of a function body.
  `?` anywhere else is refused.
- Refinement maps are elaborated at load, so a map without a meaning refuses
  the model. The refinement itself is still pending and stays in the scope.

## Scope

Full means that the model asks for nothing beyond what the theorem says.
Projected means that the ledger's `exclusions` column lists settings that are
not checked, such as fairness, temporal properties or a refinement. `expect`
is one of them: it never selects a verdict. The scope is part of the claim,
and it is the scope that v1.0 computes.

`loaded` is not a verdict. It says that the model has a meaning and this many
initial states, and that the search passed 1700 states or its time limit.
`resource` says that Lean ran out of memory, stack or time.

## Limits

- Sets built by a binder may have at most 4096 elements, and evaluation has
  fuel 1024. Past either, the result is a gap, which supports no claim.
- State constraints, terminal restrictions and action constraints are refused.
  Another lane owns them.
- Floats, generic functions, binders over tables and `mod`-level declarations
  of simulation models are refused. Rationals are supported, but nothing that
  holds one can be a set element or a table key, because their order differs.
- There is no symmetry reduction. The state count is that of the full graph.
- Agreement with v1.0 is proved model by model. There is no theorem that
  covers every graph.
- That the evaluator means what the Rust engine does is tested, not proved.
- v1.1 accepts a few programs that the Rust engine refuses, such as a struct
  pattern in a `let`, or `let n: Nat = e?;` where `e` holds an `Int`.
- A declaration may not take a built-in name, such as `one_of` or `Result`.

## Checks

The recipes take absolute paths. Lean is stock 4.37.0. No recipe writes to
the repository.

```sh
just build BUILD LEAN                      # the modules, warnings as errors
just controls BUILD OUT LEAN DUMP          # negative controls
just prove BUILD OUT LEAN DUMP             # all 294 identities, 10 jobs
just prove-some BUILD OUT LEAN DUMP barriers::six lock_hs::two_procs
just differential v11_coverage.tsv SPOCK   # ledger against the Rust engine
just edges BUILD OUT LEAN DUMP SPOCK       # small models against the engine
just pins                                  # nothing pinned or frozen changed
just manifest OUT                          # hashes of a run
```

`prove` exits with an error if a proof is rejected, or if any v1.0 outcome
changes or lacks its agreement proof. Each root passes `V11Audit.lean`: only
`propext`, `Classical.choice` and `Quot.sound`, no legacy or search constant
or import, and a real dependency on the v1.1 reader.

`controls` breaks one thing at a time in a model that the same run proves or
loads unchanged. A changed source must be refused for the expected reason,
and the kernel then proves `Silent`: it has no `Safe` and no `Violation` in
any scope. A changed certificate must fail its check or be rejected by Lean.

The corpus does not reach every corner of the language. `edges` runs the
search and the Rust engine on 182 small models of overflow, division signs,
`Nat` boundaries, shadowing, imports, guards, choice, deadlock and the order
of values.

Earlier versions gave false `Safe` results that no corpus identity exposed.
Each of these is now a control:

- looking up `Some(-1)` among `Option<Nat>`s;
- a constant with the name of a constructor, or a function named `one_of`;
- the lowest `i64` modulo `-1`;
- a set or table whose elements or keys hold a rational inside a struct;
- `let x: Bool = one_of({1, 2})`, whose annotation was not checked;
- alternatives that bind one name as `Nat` and as `Int`;
- `init`, `next` or a called action that returns another type;
- a constant with the name of an imported constructor, which the shared linker
  misread before v1.0.1.
