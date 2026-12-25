# One proof for every value of a number (experimental)

A result about a model for **every allowed value of a number that the model fixes**. The user names the constant and its values:

    just prove BUILD OUT LEAN DUMP spock/examples/stock_ledger.spock::conserved STOCK=0..9223372036854775807

The source is read as it is. It says nothing of this, and the constant and its values are parts of the claim. The invariant is the
source's own `inductive` list, or its checked invariants if it has no such list. No value is listed, there is no Lean for a model, and one policy (`NumberHint.options`) serves all.

## What is proved

| Model | Constant | Values | Result |
| --- | --- | --- | --- |
| `stock_ledger::conserved` | `STOCK` | 0 to 9223372036854775807 | safe |
| `stock_ledger::lost_unit` | `STOCK` | 1 to 9223372036854775807 | fails, with one trace for all: (n, 0), (n-1, 1), (n-1, 0) |
| `stock_ledger::lost_unit` | `STOCK` | 0 | safe: there is nothing to lose |
| `natural_stock::two_units` | `STOCK` | 0 to 9223372036854775807 | safe |
| `natural_stock::lost_unit` | `STOCK` | 1 to 9223372036854775807 | fails, with the same trace |
| `museum_capacity::ticketed_entry` | `CAPACITY` | 1 to 9223372036854775807 | safe, for its three visitors |
| `museum_capacity::open_door` | `CAPACITY` | 3 to 9223372036854775807 | safe: all three visitors fit |
| `museum_capacity::open_door` | `CAPACITY` | 2 | fails when the third one enters |
| `ddmin::ddmin_protocol_singleton` | `BUDGET` | 96 to 9223372036854775807 | its three invariants hold; its step property is not in the claim |
| `history_idioms::naive_prev_distinct` | `MAXREV` | 2 to 9223372036854775807 | fails, with one trace of three states |

9223372036854775807 is the greatest literal that the language has. `ticketed_entry` with no place at all is a deadlock, so 0 is refused there.

The first two results were known: [`parametric`](../../parametric/README.md) proves them with seven modules made for this model, in the
v1.0 semantics. The others are new, and nothing was written for them.

## The claim

`NumberStatementV11.NumberClaim g m o x lo hi scope constraints pending out` stands beside `SourceStatementV11.Claim` and changes nothing in
it. For each `n` from `lo` to `hi` it gives `Claim` itself, with today's reader `readC`, for `withNumber g o x n`: the graph in which
model `o` gives the number `n` to `x`. `o` is `m` or the model from which `m` gets the constant. The outcome may depend on `n`, as a trace does.

- `at_source` gives today's `Claim` on the graph as it is written, if its own number is one of these.
- `exclusive`: no number is in both a safe claim and one of a failure.
- Numbers below 0 are left out, since the parser has no such literal.
- What today's `Claim` does not check is named in `scope` here too: `inductive`, `expect`, `symmetry` and `step_properties` in the models above.

## How it is proved

1. `number_read` finds one *lifted* program, which takes the number as an argument, and the kernel checks that today's reader gives this
   program for every `n` (`NumberRead`, `NumberLoad`, `NumberLift`).
2. A state is paired with the number (`NumberPair`). To the symbolic checker of [`v11_sym`](../v11_sym/README.md) this is an ordinary model with one
   more integer in its state, which never changes. `look_drops` carries what it finds back to the source.
3. `NumberSafe` gets safety for each number from one inductive invariant. `NumberLoss` follows one trace of terms.
4. `NumberHint` looks for both with the search of `v11_sym`. It is not trusted.

## What it does not cover

Each of these ends as `open` or as an error, and nothing is proved:

- a model that computes with the constant alone, such as `3 * T` or `N - 1`: the reader folds it, so the program changes its shape;
- a type or a range of a binder with the constant as a bound, such as `0..=N` or `any i in 1..=N`;
- state and step constraints, temporal properties and refinement;
- a model whose name, or that of a model it extends, is also the name of a model in an imported file;
- a constant with a value outside the model, more than one constant that varies, numbers below 0;
- an invariant that is not inductive for all of the numbers. None is searched for;
- failures whose trace has another length for other numbers, such as those of `open_door` for 1 and 2 together. Ask for them one by one.

## Run it

`just build BUILD LEAN`, then `just check BUILD OUT LEAN DUMP`. It proves every row of `targets.tsv`, allows Lean's three standard axioms and
no other, and then has these refused:

- by the search: domains with a value that fails, that deadlocks or that no literal has; a false invariant, one that is not inductive,
  sources without a guard, and a model name that an imported file has too;
- by the kernel: a good certificate for another source, another model or a wider domain.

`just replay BUILD OUT LEAN DUMP SPOCK` also has the engine check the failing models at several of the numbers, and compares its trace with that of the
claim. On GitHub, `just hosted <branch> number` in `v11_sym` runs `check`.
