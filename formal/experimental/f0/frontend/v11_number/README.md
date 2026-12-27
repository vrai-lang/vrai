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
| `coffee_can::hundred_beans`, `thousand_beans`, `three_thousand_beans` | `MAX_BEAN_COUNT` | 1 to 4611686018427387903 | partial: states, steps and deadlock are safe; `fairness` and its two eventualities are not in the claim |
| `pcr_clean::five` | `DNA` | 1 to 2147483647 | safe, with its step property |
| `pcr_clean::five` | `PRIMER` | 1 to 2147483647 | safe, with its step property |

The domain is part of every claim, and none is unbounded. 9223372036854775807 is the greatest literal that the language has. For `coffee_can` the
domain ends at 2^62 - 1, since at 2^62 the guard of `init` adds two numbers whose sum is no `Int`. The Rust engine lists a range only up to
2^55 - 1 values, and past that a type with at most 16,777,216, so nothing here says that it can run these models at large numbers. It is listed
beside `barrier` in [`v11_family`](../v11_family/README.md). The domains of `pcr_clean` were chosen, and are not the greatest that hold. `ticketed_entry` with no place at all is a deadlock, so 0 is refused there.

The first two results were known: [`parametric`](../../parametric/README.md) proves them with seven modules made for this model, in the
v1.0 semantics. The others are new, and nothing was written for them.

## The claim

`NumberStatementV11.NumberClaim g m o x lo hi scope constraints pending out` stands beside `SourceStatementV11.Claim` and changes nothing in
it. For each `n` from `lo` to `hi` it gives `Claim` itself, with today's reader `readC`, for `withNumber g o x n`: the graph in which
model `o` gives the number `n` to `x`. `o` is `m` or the model from which `m` gets the constant. The outcome may depend on `n`, as a trace does.

- `at_source` gives today's `Claim` on the graph as it is written, if its own number is one of these.
- `exclusive`: no number is in both a safe claim and one of a failure.
- The claim requires a nonnegative lower endpoint, even for an `Int` constant.
- What today's `Claim` does not check is named in `scope` here too: `inductive`, `expect`, `symmetry` and `step_properties` in the models above.

For a model with step properties, or with the number in a type, the claim is `CountStatementV11.CountClaim` of `v11_family` instead. It says
`StepStatementV11.Claim` for each number, so the step properties are in it. `targets.tsv` names what each result leaves out.
`ddmin_protocol_singleton` leaves them out because its source does not get through `count_read` at default heartbeats.

## Where signed intervals stop

Both `NumberClaim.natural` and `CountClaim.natural` require `0 ≤ lo`. At the signed minimum that premise is false,
even for a model that never uses the constant. Relaxing `domainOk` alone cannot produce either theorem. Of the
[137 requests](../../../../../docs/research/2026-12-26-kernel-families.md) stopped there, zero advance and zero gain
a proof from the literal lemma. This follows from the unchanged premises and driver, without a corpus rerun.

`F0.V11.Number.closed_number` checks a literal across the signed 64-bit range for `Int`. A `Nat` still needs a proof of
nonnegativity. Spock parses the signed minimum as a single literal, but parses `-1` as negation of `1`.
A signed claim would need to specify how the replacement graph represents negatives and justify the connection to
the parsed source. In particular, the positive magnitude of the signed minimum does not fit in an `Int`.

After a claim decision, the constant pass would need to distinguish the resolved type before substituting a negative
value. Its current shortcut accepts both types under a shared nonnegativity premise. The reader and certificate
commands would also need signed endpoints and proofs over the entire requested interval. Every intermediate operation
must still fit, including negation. A failed check cannot be repaired by dropping inputs from the interval.

## How it is proved

1. `number_read` finds one *lifted* program, which takes the number as an argument, and the kernel checks that today's reader gives this
   program for every `n` (`NumberRead`, `NumberLoad`, `NumberLift`).
2. A state is paired with the number (`NumberPair`). To the symbolic checker of [`v11_sym`](../v11_sym/README.md) this is an ordinary model with one
   more integer in its state, which never changes. `look_drops` carries what it finds back to the source.
3. `NumberSafe` gets safety for each number from one inductive invariant. `NumberLoss` follows one trace of terms.
4. `NumberHint` looks for both with the search of `v11_sym`. It is not trusted.

For a `CountClaim`, `count_read` gives the program of each number, `count_lift` matches it with one lifted program (`NumberCount`), and `NumberStep`
judges each step by `SymEdge` on pairs with one number. A range in the state type is one more invariant (`NumberType`), proved with the
others. For a half-open type `0..N`, the reader stores the upper endpoint as `N - 1`. The proof checks `x < N` and shows that this
agrees with `x <= N - 1` for every integer. A choice from a range that ends at the number is followed by the rule `.range` of `v11_sym`.

### Initial paths

Different inputs can need different choices to get a first state. The writer first tries one path for the whole interval.
If comparisons with the input block that search, it uses their integer boundaries to partition the interval. Each piece
needs a path that succeeds throughout it and a certificate for **every** start on that piece. `starts_cover` shows that each
requested input belongs to a piece checked by `startCheck`. The step proof and invariant still cover the entire request.
The same rule applies to the step property table.

Only comparisons from the first search supply arithmetic cuts. This handles a choice between zero and positive inputs over
the full nonnegative domain. It does not build a new case for each successive unfolding of a recursive function.

Some operations need the input itself. For example, `one_of(maps(keys, values))` needs the possible values at each key,
even when `values` is a range bound in a preceding `let`. If the path is stuck, the writer can ask whether the evaluator
would split the input cell on a short interval (at most `spanMost` inputs, with upper endpoint at most `listed`).
If so, it tries checked singleton pieces. Each has a known input, and the map check still uses one independent cell per
key. The path search visits candidate maps in product order and stops at a witness. It shares its budget across pieces.

The reader can fold a short range to a list or keep a long one as an operator. When this distinction prevents the
linker from reducing with a variable input, `number_read` can prove the same reader equation for each requested literal
on a short interval. The kernel checks every equation and the proof that these literals cover the interval.

The existing `opMaps` bound applies even when only the first map is needed as a witness. For two keys and values
`0..=n`, `(n + 1)²` first exceeds `mostMaps` at 189812531. That prevents a proof over the full range of Bakery's
`MAX_NAT`. A size reported for a stalled first choice is a search diagnostic and gives no verdict or coverage credit.

### Invariants derived from `init`

If the declared invariants and the types are not enough, the search also tries what `init` requires of its choices, found by `guards.py` of
[`v11_sym/auto`](../v11_sym/auto/README.md). For `coffee_can` that is `1 <= black + white` and `black + white <= MAX_BEAN_COUNT`. Such a predicate is a suggestion: the
kernel checks that every start has it and every step keeps it, no declared invariant is replaced, and the claim does not mention it. The
column `from_init` of the results counts them, and the certificate names them under `derived`.

## What it does not cover

Each of these ends as `open` or as an error, and nothing is proved:

- a model using the plain `NumberClaim` route that computes with the constant alone, such as `3 * T` or `N - 1`. The reader folds it, so the program changes its shape;
- other computed type bounds such as `0..=2 * N`, and a loss of a model with the constant in a type;
- a binder of a formula with the constant as a bound, such as `all i in 1..=N`. Only a choice of an action may have one;
- state and step constraints, temporal properties and refinement;
- a model whose name, or that of a model it extends, is also the name of a model in an imported file;
- a constant with a value outside the model, more than one constant that varies, numbers below 0;
- an invariant that is not inductive for all of the numbers. None is searched for but what `init` requires;
- failures whose trace has another length for other numbers, such as those of `open_door` for 1 and 2 together. Ask for them one by one.

The four [binding refusals](../../../../../docs/research/2026-12-26-kernel-families.md) all fail the `ownerOf` premise
shared by both claims. In `barriers` and `ewd998`, the imported file has a model of the same name that also sets `N`.
In `write_through_cache`, only the entry file sets `Q_LEN`, but `internal_memory` also declares `live` and `two_procs`.
The premise requires a unique model name across the graph before inspecting its settings.

Both `token_ring::six` requests now pass the type-bound check. Neither full interval satisfies the declared assumption
`N <= M + 1`. With `M = 6`, the interval for `N` includes 8. With `N = 6`, the interval for `M` includes 1.

## Run it

`just build BUILD LEAN`, then `just check BUILD OUT LEAN DUMP`. It proves every row of `targets.tsv`, allows Lean's three standard axioms and
no other, and then has these refused:

- by the search: domains with a value that fails, that deadlocks or that no literal has; a false invariant, one that is not inductive,
  sources without a guard, and a model name that an imported file has too;
- by the search, for changed copies of `coffee_can`: a last bean or two black beans that block, a start with no bean or too many, a second way to
  start that breaks what the first requires, a step that loses it, a step that takes no bean out, a false step property, and a type that a state leaves;
- by the search, in a model of its own: a state where an action faults, which is reported as a fault and not as a deadlock. A state where every action
  is off is a deadlock, and the same model ends as a violation;
- by the kernel: a good certificate for another source, another model or a wider domain, and that of `coffee_can` for five of those copies.

A copy of `coffee_can` whose last step builds an equal state has to stay safe.
For a field of type `0..STOCK`, starting at `STOCK - 1` must prove safe for every positive stock. Starting at `STOCK` must stay open.

`initial_paths.spock` checks a choice that depends on the input and a recursive initializer with a step property. The
negative controls remove the only start at an interior value and try to reuse a certificate beyond its last endpoint.

`map_values.spock` checks map values over four input sizes. The first map always gives zero. A second model requires
zero for every map, which fails as soon as the second key can hold one. Another control reuses the original proof
after doubling the value read from the map.

`just replay BUILD OUT LEAN DUMP SPOCK` also has the engine check the failing models at several of the numbers, and compares its trace with that of the
claim. On GitHub, `just hosted <branch> number` in `v11_sym` runs `check`.
