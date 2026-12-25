# One proof for every size (experimental)

A proof that a model is safe for **every positive number** of elements of one of its types, taken from the source alone.
`tcommit::three_rms` has one. These claims are counted apart from the results for single models.

## The claim

`FamilyStatementV11.FamilyClaim g m T scope constraints pending deadlock` stands beside `SourceStatementV11.Claim` and changes
nothing in it. It says that, for every `N > 0` and every list `ls` of `N` names that are free in the source, model `m` of
`withAtoms g m T ls` loads, starts, and has no reachable state that fails. `withAtoms` changes the atoms of `T` and nothing else.

- `N` is a variable of the statement, and nothing in it is an upper bound. `exists_fresh` shows that each `N` has such names.
- `at_source` gives today's `Claim` on the graph as it is written, and `at_size` gives it for any other size up to 4,096.
- `deadlock` says whether the source checks deadlock. It is `false` for `tcommit`, so a claim there says nothing about deadlock.
- The reader is `readUpTo limit`, for every `limit` that is at least `N` and 4,096. Today's reader refuses a binder over more than
  4,096 values, so `Claim` is false for larger models, whatever they do. With 4,096 the two readers are equal (`readUpTo_budget`).

`readUpTo` is not a second reader that somebody has to compare with the first. `abstract_constant` takes `readC` and every
definition under it that mentions the budget of binders, and makes that budget a parameter. For each copy the kernel checks
that it is the original again when the parameter is.

## The bridge

    family_read p "graph.json" "model" "T"

gives the program `p.program N` with `N` as a variable, and these theorems:

| Theorem | It says |
| --- | --- |
| `p.varies` | the source gives `T` its atoms once, under free names |
| `p.described` | scope, constraints and open requests are the same at every size |
| `p.reads` | for all names and limits, the reader gives `p.program N` with the states that `init` returns |
| `p.today` | `readC` gives `p.program` at the size of the source, on the graph as it is |
| `p.claimed` | `FamilyClaim` holds if `p.program N` starts and is safe for all `N > 0` (`SafeAt`) |

The command gets a graph, a model and a type, and has no other input. `FamilyReader`, `FamilyLoad` and `FamilyBridge` prove once, for any
source, the parts of the reader that look at the names: that they are distinct and not reserved, the table of constructors, and
the domain of a binder. The kernel evaluates the rest with the names as a variable.

## The proof

    family_safe p "graph.json" "model" "T"

has the same input and proves what the bridge left open. It gives `p.safe` (`SafeAt` for all `N > 0`), `p.every` (`FamilyClaim`) and
`p.source` (today's `Claim` on the source as it is, which follows from `p.every`).

Take any `N` and any state of `N` atoms on which the invariants hold. If its step goes wrong (a fault, a gap, or a next state
that breaks an invariant), then a few atoms show it: those that the step acts on, and those that decide a guard or an
invariant. `bound` computes how many from the text of the model. For `tcommit` it is three: the manager that acts, and the two that
`consistent` compares. Keep those atoms of the state and drop the others. This *view* is a state of a few atoms on which the
invariants hold too, and the same step goes wrong there. So the kernel looks for such a small state (`checks`), and if there is none, no
state of any size goes wrong (`safe_every`).

This is no test of sizes 1 to 3. The states that `checks` looks at need not be reachable, and stand for the views of states of
all sizes. `N` is a variable from the first line of the theorem to the last. But the kernel does go through all small values
of the state's shape, up to `bound` atoms, and that is where the cost grows.

| File | What it proves |
| --- | --- |
| `FamilyShape` | what a view is, and that each state has one among finitely many `values` |
| `FamilyExpr` | an expression that uses only atoms it holds gives the same on a state and on its view |
| `FamilyWindow` | how many atoms it takes to see that a condition is true, that it is false, or that it has no value |
| `FamilyAct` | the same for what a step gives |
| `FamilySafe` | `safe_every` |

All of this is proved once, for any program. The command only writes down the program and the declared type of the state, and the
kernel checks both. If it refuses, it says why: with how many atoms the invariants are not preserved, or that no fixed number is enough. A
refusal is no counterexample, since the small state may be unreachable. `family_breaks` replays a real trace, if today's search finds one.

## What it does not cover

Each of these is refused, and none is read wrongly:

- a source that names an atom of `T` (`controls/named.spock`);
- a binder over a type that contains `T`, such as `(T, T)` or `Set<T>` (`controls/inner.spock`). `all a: T, b: T` is two binders, and is covered;
- a model with constants;
- more than one type that varies;
- a model that checks deadlock (`controls/stuck.spock`), has constraints, or bounds its state type;
- an invariant or a guard that is true only because of some atom among all, such as `exists a: T` as an invariant or `all` under
  `exists` (`controls/some.spock`);
- a state that holds something other than Booleans, structs, variants, sets of those, and maps from `T`;
- an invariant that is true but not inductive. The author has to strengthen it.

The budgets of the evaluator (4,096 for the subsets of a set, the maps between two sets and an integer range) are as they were.

## Run it

`just build BUILD LEAN`, then `just prove BUILD OUT LEAN DUMP`. On GitHub's runners it is the suite `family` of
`../v11_sym` (`just hosted <branch> family`). It takes the models of `targets.tsv`, whose sources are the pinned ones of the
census, holds each to 600 CPU seconds and 8,000 MB with Lean's default heartbeat limit, and allows Lean's three standard axioms and no other.
`two_phase` is only read, because it checks deadlock. The controls:

- without `can_commit()` in `commit`, the invariants are not preserved with two atoms, and a failing trace of that source is replayed;
- the bridge of one source is refused for the other, and so is a type that the model does not give atoms;
- `controls/late.spock` fails with three atoms and with no fewer, and is refused at three;
- each source named above is refused for its own reason;
- today's reader stops at 4,097 atoms with `binder budget`. This is observed by running it, and is no theorem.
