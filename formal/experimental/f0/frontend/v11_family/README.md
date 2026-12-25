# One proof for every size (experimental)

A claim that a model is safe for **every positive number** of elements of one of its types, and the proof that the program it is
about is the one in the source. **No model is proved safe here yet.** `p.claimed` (below) names what is missing.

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

## What it does not cover

Each of these is refused, and none is read wrongly:

- a source that names an atom of `T` (`controls/named.spock`);
- a binder over a type that contains `T`, such as `(T, T)` or `Set<T>` (`controls/inner.spock`). `all a: T, b: T` is two binders, and is covered;
- a model with constants;
- more than one type that varies.

The budgets of the evaluator (4,096 for the subsets of a set, the maps between two sets and an integer range) are as they were.

## Run it

`just build BUILD LEAN`, then `just bridge BUILD OUT LEAN DUMP`. It reads the models of `targets.tsv`, whose sources are the pinned
ones of the census, allows Lean's three standard axioms and no other, and runs the controls:

- without `can_commit()` in `commit`, the source has another program, and the bridge of one is refused for the other;
- a type that the model does not give atoms, and the two sources above, are refused;
- today's reader stops at 4,097 atoms with `binder budget`. This is observed by running it, and is no theorem.
