# One proof for every size (experimental)

A proof that a model is safe for **every positive number** of elements of one of its types, taken from the source alone.
`tcommit::three_rms` has one, for the model and its invariant as they are published. `two_phase` has one too, but only for a copy in
which an author wrote three more invariants (`models/two_phase_inductive.spock`), so it is no automatic proof. For `two_phase_btm`
only the bridge below is there, and no proof of safety yet. These claims are
counted apart from the results for single models.

    just prove BUILD OUT LEAN DUMP spock/specs/tcommit.spock::three_rms RM=1..

names what varies and its domain, and the model file is not changed. The domain is always every number from 1 up. One with an upper
bound, or that starts elsewhere, is refused. The claim records both, as `T` and `0 < N`. A request ends as `safe`, with the method, its bound and
the cost, or as `open` with the reason. The method here is `cutoff-enumeration (bound=k)` of docs/F0030-proof-direction.md: Lean proves that the states of up to
`k` elements suffice for every size, and computes `k` from the source.

## The claim

`FamilyStatementV11.FamilyClaim g m T scope constraints pending deadlock` stands beside `SourceStatementV11.Claim` and changes
nothing in it. It says that, for every `N > 0` and every list `ls` of `N` names that are free in the source, model `m` of
`withAtoms g m T ls` loads, starts, and has no reachable state that fails. `withAtoms` changes the atoms of `T` and nothing else.

- `N` is a variable of the statement, and nothing in it is an upper bound. `exists_fresh` shows that each `N` has such names.
- `at_source` gives today's `Claim` on the graph as it is written, and `at_size` gives it for every other size.
- `deadlock` says whether the source checks deadlock. It is `false` for `tcommit`, so a claim there says nothing about deadlock. It is `true`
  for `two_phase`, whose claim says that some step is always possible.
- The reader is `readC`, as in `Claim`.

## The bridge

    family_read p "graph.json" "model" "T"

gives the program `p.program N` with `N` as a variable, and these theorems:

| Theorem | It says |
| --- | --- |
| `p.varies` | the source gives `T` its atoms once, under free names |
| `p.described` | scope, constraints and open requests are the same at every size |
| `p.admitted` | admission passes for all free names, with the same plan |
| `p.reads` | for all names, `readC` gives `p.program N` with the states that `init` returns |
| `p.today` | `readC` gives `p.program` at the size of the source, on the graph as it is |
| `p.claimed` | `FamilyClaim` holds if `p.program N` starts and is safe for all `N > 0` (`SafeAt`) |

The command gets a graph, a model and a type, and has no other input. `FamilyReader`, `FamilyLoad` and `FamilyBridge` prove once, for any
source, the parts of the reader that look at the names: that they are distinct and not reserved, the table of constructors, and
the domain of a binder. The kernel evaluates the rest with the names as a variable.

There is one more place. If a source quantifies over `T` in `fairness`, or lists `T` in `symmetry`, admission checks that `T` has atoms and that their
names differ. For a variable list of names these are facts and no computation. `FamilyEval` evaluates admission with those two facts, and
`p.admitted` is the result. Such settings are not covered by the claim, which names them in its scope.
Constants are covered if their values do not depend on `T`.

For the domain of a binder, the proof replaces one function inside the reader by an equal one. `abstract_constant` writes a copy of `readC` with
that function as a parameter, and the kernel checks that the copy is `readC` again when the parameter is the original. No statement mentions the copy.

## The proof

    family_safe p "graph.json" "model" "T"

has the same input and proves what the bridge left open. It gives `p.safe` (`SafeAt` for all `N > 0`), `p.every` (`FamilyClaim`) and
`p.source` (today's `Claim` on the source as it is, which follows from `p.every`).

Take any `N` and any state of `N` atoms on which the invariants hold. If its step goes wrong (a fault, a gap, a next state
that breaks an invariant, or no step at all where deadlock is checked), then a few atoms show it: those that the step acts on, and
those that decide a guard or an invariant. `bound` computes how many from the text of the model. For `tcommit` it is three: the
manager that acts, and the two that `consistent` compares. Keep those atoms of the state and drop the others. This *view* is a
state of a few atoms on which the invariants hold too, and the same step goes wrong there. So the kernel looks for such a small
state (`Checked`), and if there is none, no state of any size goes wrong (`safe_every`).

This is no test of the model at sizes 1 to 3. The small states need not be reachable, and stand for the views of states of all
sizes. `N` is a variable from the first line of the theorem to the last. But the kernel does go through all states of up to `bound`
atoms on which the invariants hold, and that is where the cost grows. It gets them by one atom at a time (`pool`), and checks
them in theorems of about 24 steps each, so that memory does not grow with their number. Lean's default heartbeat limit counts for
each of these theorems.

| File | What it proves |
| --- | --- |
| `FamilyShape` | what a view is, and that a view on one atom more is among finitely many (`ext`) |
| `FamilyExpr` | an expression that uses only atoms it holds gives the same on a state and on its view |
| `FamilyWindow` | how many atoms it takes to see that a condition is true, that it is false, or that it has no value |
| `FamilyAct` | the same for what a step gives, and for having no step |
| `FamilySafe` | `safe_every` |

All of this is proved once, for any program. The command only writes down the program and the declared type of the state, and the
kernel checks both. If there is no proof, it says why: with how many atoms the invariants are not preserved, or that no fixed number is enough. A
refusal is no counterexample, since the small state may be unreachable. `family_breaks` replays a real trace, if today's search finds one.

## What it does not cover

Each of these is refused, and none is read wrongly:

- a source that names an atom of `T` (`controls/named.spock`);
- a binder over a type that contains `T`, such as `(T, T)` or `Set<T>` (`controls/inner.spock`). `all a: T, b: T` is two binders, and is covered;
- a constant whose value depends on the atoms of `T` (`controls/sized.spock`);
- more than one type that varies;
- a model that has constraints or a `terminal` predicate, or bounds its state type;
- deadlock, if it takes a guard over all atoms to see that an action under `any a: T` is not enabled;
- an invariant or a guard that is true only because of some atom among all, such as `exists a: T` as an invariant or `all` under
  `exists` (`controls/some.spock`);
- a state that holds something other than Booleans, structs, variants, sets of those, and maps from `T`;
- an invariant that is true but not inductive, as in `two_phase` as published. The author has to
  strengthen it in `invariants`: the source's `inductive` list is not read yet, as `v11_number` reads it.

The evaluator keeps its limits on the subsets of a set, the maps between two sets and an integer range.

## Run it

`just build BUILD LEAN`, then `just check BUILD OUT LEAN DUMP`. On GitHub's runners it is the suite `family` of
`../v11_sym` (`just hosted <branch> family`). It takes the models of `targets.tsv`, whose sources are the pinned ones of the
census or such a source with more invariants, holds each to 600 CPU seconds and 8,000 MB, and allows Lean's three standard axioms and
no other. The controls:

- without `can_commit()` in `commit`, the invariants are not preserved with two atoms, and a failing trace of that source is replayed;
- the strengthened `two_phase` is refused if the manager commits without all votes, and `two_phase` as published is refused;
- the bridge of one source is refused for the other, and so is a type that the model does not give atoms;
- `controls/late.spock` fails with three atoms and with no fewer, and is refused at three;
- `controls/stuck.spock` ends without a step, is refused for that, and its trace to the deadlock is replayed;
- each source named above is refused for its own reason;
- the reader takes 4,097 atoms, one more than it once did. This is observed by running it. That it takes any number is `p.reads`.
