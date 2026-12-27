# Imports, shared handlers and guarded syntax: the interface of 16P

`Import.flatten` stands before the path of 15P. It makes one file of a source with imports, an inherited model or a
handler for two effects, and `compose` and `readR` read that file as before. No module of 13G, 13H or 15P changes its
meaning, and their theorems hold for the flat file. This file closes the first two items that `TASKS_COMPOSE.md` lists
under "No verdict yet".

| File | What it is |
| --- | --- |
| `V11LinkImports.lean` | `flatten`, the account of places, and the verdicts `SafeI`, `ViolationI`, `SilentI`. Part of the statement. |
| `../statement_v11/ComposeStatementV11.lean` | `ImportClaim`, beside `Claim`, which is as it was. Unsigned. |
| `V11LinkImportsDuty.lean`, `V11LinkImportsCert.lean` | What an open fair request owes besides fairness, and its checks. |
| `V11LinkImportsQuote.lean`, `V11LinkImportsSearch.lean` | `flat%`, `flatComposed%`, `flatContext%`, and the untrusted search. |
| `V11ElabPredicate.lean` | The adapter for predicates with patterns. No verdict uses it. |
| `V11LinkImportsTargets.lean`, `V11LinkImportsControls.lean` | `token_ring`, and the files of `controls/imports`. |

```
cd controls/imports
just build BUILD LEAN
just controls BUILD OUT LEAN DUMP [SPOCK [NARROW]]
just rust TARGET          # spock_types without features, with each narrow one, and with upstream
```

SPOCK is the engine of `controls/generic` (`just engine`), NARROW the one of `controls/imports`.

## The normalized graph

```lean
structure Flat where graph : Graph; items : List Place; origins : List Origin; copies : List Copy
def flatten (g : Graph) (m : String) : Except String Flat       -- "imports: .." in the search if refused
def SafeI g m route scope := ∃ n, flatten g m = .ok n ∧ SafeQ n.graph m route scope
```

- **Names.** The entry keeps its names. `x` of module `a::b` is one identifier, `a::b::x`, which no source can write.
  A name is resolved in the scope of its own file by `Link.scopes`, with the locals around it. Without an expected
  type, a bare constructor must be visible and unique across units.
- **Constants.** `const N = e` in a `use` is resolved where the `use` stands. Every constant with a value becomes an
  entry behind those of the model, so the entries that a model writes keep their places. For a model binding
  `const N = C;`, a visible constant wins. If `C` is unbound, `modelValue` follows the declared type of `N` through
  aliases and looks for `C` among that type's constructors. This leaves the scope of other expressions unchanged.
- **Inheritance** as in `merge_models`, but each `type I = H;` is an entry of its own. `type Net = Fifo;` replaces the
  inherited binding of `Net` and no other, also if another unit has a `Net`.
- **A handler for two effects** has one copy for each, `H as I`. When the effects declare the same operation
  names, one implementation can serve both copies. Each copy must conform to its own effect. Defining a method
  twice on the same handler still fails before copying.
- **Nothing to do.** One file, no inherited handler and no shared one: the source stays as it is (`flatten_plain`,
  `safeI_plain`, `import_plain`).

## Origins

A place in a verdict or a claim is one of the flat model. `origins[i]` has its source:

```lean
inductive Origin | entry (file model : String) (position : Nat) | value (at_ : Place) | given (at_ : Place) (position : Nat)
```

`flat_placed` proves, for every source that is flattened: each declaration and entry has the span that is written at its
place; every declaration of every file is there, but for imports and the models of imported files; every entry that the
model itself writes is there; no two declarations share a name and no two entries a key. `import_places` says it of each
constraint, step setting and request of a claim. `import_fixed` and `import_exclusive` are as in 15P.

The proofs do not say that a name resolves as in the engine. That is the definition in `Env`, and the controls compare
its results with the engine.

## `token_ring::live` for 16T

All of this is in `V11LinkImportsTargets`, with `ring := inputGraph% "token_ring.json"`.

| What | Where |
| --- | --- |
| The states are safe. Open: `("fairness", 5)` and the request `⟨6, 0⟩` with standing `.fair` | `liveClaim` |
| Entry 5 is `live` 0 of the source, entry 6 is `live` 1. After the bindings are out they are 4 and 5 | `liveOrigins` |
| Spec `ring_spec::main`, map `State::as_spec`, target `ring_spec::State` | `liveOpen` |
| The map and the actions, compiled in the environment of the model | `live.asks : Duty`, `duty_runs` |
| Every start maps to a start, every step to a step or to none (`Refined.Holds`) | `liveOwes` |
| At every state: if `arrive` can change the image, `deliver` can run, and each `deliver` maps to an `arrive` | `liveFollows` |
| A state with the token in flight where both can run | `liveWaits` |

`Owes` is no verdict on the request. What is left for 16T is the step from `liveFollows` to `WF(deliver) ⇒ WF(arrive)`
over behaviors, with its own reading of `fairness` in the model and in the spec. `live.asks.act owner name v` runs one
action. Its names are those of the flat file: `State` and `ring_spec::State`.

The negative control: without `fairness` the model may stay at the state of `liveWaits` for good, which maps to a
behavior that is not fair to `arrive`. The engine reports `refines ring_spec::main via State::as_spec: fairness` for that
source. `Owes` and `Follows` still hold there, so they alone must not close the request. With a guard that lets a
delivery wait, `Follows` is refuted. With another `N` or another map, `Owes` is.

## Predicates with patterns

```lean
def predicate (state : TypeExpr) : Expr → Except String Predicate      -- a closure of a formula
def Predicate.taken (p : Predicate) (locals : List Param) : List Param
def Predicate.fn (p : Predicate) (name : Ident) (locals : List Param) : FnItem
```

The function takes the states in the order of the closure and then the locals of the formula that its body uses, but for
names that a pattern binds. Each pattern is a `let` in front of the body, first state first. Add the function to the
items, `link` it, and call it with the states and the values of `taken`. A pattern that not every state matches is
refused by the reader, not here. `liftedAgrees` compares one with the same predicate written by hand.

## The Rust gates

| Feature of `spock_types` | Admits |
| --- | --- |
| `experimental-struct-lets` | irrefutable struct patterns in `let`, also inside a tuple and in the view of a fairness |
| `experimental-action-guards` | guards of `match` arms in actions |
| `experimental-predicate-patterns` | patterns as parameters of a predicate in a formula |

Each is off by default and works alone. `experimental-upstream` turns on all three, and generic functions as before. A
refutable `let` is refused under every one, and a ghost field still needs `experimental-ghost-carriers`.

## Controls

21 models of 7 sources, each compared with both engines, and 53 changes of a source, each with a proof of what it has
then. 6 variants of the ring for `Owes` and `Follows`, and 4 of the predicate.

## For the integrator

- `p1_compose.json` has `V11LinkImports` and a new digest of the statement.
- The recipe `admission-test` in the root `justfile` runs one feature at a time, and does not list
  `experimental-action-guards` and `experimental-predicate-patterns` yet.
- To judge these rows in the corpus, `cli/` and `prove.py` have to call `flatten` first. The CLI needs
  `spock_types/experimental-struct-lets` for `order_pipeline`, and nothing else.

## Open

- The request of `live`, until 16T.
- Refused here, though the engine has a verdict: a map or an invariant that compares handlers, a closure that escapes or
  that a function gives, a generic type, and an imported name that the entry declares too.
- A `test` or an `interface` item in a source that is flattened, and generic effects.
