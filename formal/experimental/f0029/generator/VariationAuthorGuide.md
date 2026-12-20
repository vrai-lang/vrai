# Independent Spock variation for state-dependent progress

Design one original protocol in which the state determines **who can
move**. It must be safe and free of deadlock for every positive number
of actors, including one. At a small size of your choice, show that no
single actor can always make progress. Submit one safe model and a short
explanation. You need no repository, compiler, proof language or test
runner.

Work from this guide alone. Choose your own protocol, data and rules.
Do not inspect, copy, rename or tune against repository fixtures, prior
submissions, generated proofs or checker feedback. Give every field a
purpose. Keep the submission private until the coordinator records it.

## Two kinds of evidence

1. **For every positive size**, the initial state must satisfy the
   requested invariants. Every enabled move, for every possible choice
   of actor, must preserve them. Evaluation must be free of faults.
   In every reachable state at least one move must be enabled.
2. **At the declared size**, find two reachable states S and T.
   For each state, list every actor for which at least one alternative
   in `next` can return a successor. Call that set E. Require
   `E(S) ≠ ∅`, `E(T) ≠ ∅` and `E(S) ∩ E(T) = ∅`. The two paths may
   branch from the initial state. They need not lie on the same run.

Count even a return that leaves the state unchanged. An enabled global
move counts for **every** actor, so none may be enabled at S or T.
Count all alternatives, including ones you did not take on either path.
Choosing different actors on two runs is insufficient if a common actor
could move at both endpoints. With two actors, the only qualifying sets
are the two different singletons. Keep the paths short. The independent
check searches the first 1,024 distinct states in breadth-first order.

## File structure and carrier

Write one UTF-8 `.spock` file. In order, declare one actor type, finite
enumerations, one `struct State`, one `impl State` and one model.
Use no imports or additional source files. Use simple, distinct
identifiers. The fragments below illustrate syntax. Substitute your
own names and fields throughout.

The **carrier** is the atom type whose size varies. Actors have identity
but no order or arithmetic. Declare the type without giving it a size.
Each enumeration has at least two distinct tags with no payloads. Use
unique tag names across all enumerations.

```spock
type Actor;
type Mark = | First | Second | Third
type Mode = | LeftSide | RightSide

struct State {
    table: Map<Actor, Mark>,
    mode: Mode,
    group: Set<Actor>,
    bit: 0..=1,
}
```

The first field must be the only map, total on the carrier and storing
enum tags. Add **one or more** fields, each an enum, a set of actors or
an integer bounded by `0..=1`. You may repeat kinds or omit kinds.
Declare all actions and predicates inside a single `impl State { ... }`
block. Begin with `init`. Return one complete record in declaration
order. Initialize the map uniformly, sets empty, enums with a tag and
bounded integers with 0 or 1.

```spock
action init() -> State {
    State {
        table: { x -> First for x: Actor },
        mode: LeftSide,
        group: {},
        bit: 0
    }
}
```

## Guards and predicates

Use this same expression language in moves and invariants. Here `Tag`
and `ModeTag` stand for literals of the corresponding enum. A bound
actor such as `x` comes from an action parameter or a quantifier.
Use a fresh name for each nested binder. In the grammar, `::=` introduces
a form and a single `|` separates alternatives. Write only the chosen
expression in the source.

```text
condition ::= self.table[x] == Tag
            | x in self.group
            | self.mode == ModeTag
            | self.bit == 0 | self.bit == 1
            | !(condition)
            | (condition && condition) | (condition || condition)
            | all x: Actor { condition }
```

`all` ranges over the whole carrier. Keep the field read on the left of
equality. Express “if P then Q” as `!(P) || Q`, substituting the actual
conditions. Parenthesize compound conditions. Avoid named actors,
tests of the size, arithmetic, comparisons between table entries,
helper calls in expressions and operations outside this grammar.
Keep expressions small. The reader has a depth budget of 256.

## Moves and dispatch

Define each move with one of the following signatures. The uppercase
placeholders below stand for a condition and a comma-separated list of
field writes. They are not Spock keywords.

```text
action move(self, x: Actor) -> State {
    require CONDITION;
    Self { ..self, WRITES }
}

action globalMove(self) -> State {
    require CONDITION;
    Self { ..self, WRITES }
}
```

Use exactly one `require` followed by one record return. A false guard
blocks that move. With a true guard, all writes happen together and read
the incoming state. List changed fields once each, in declaration order.
Omitted fields keep their values. The return has no trailing semicolon.

* Update the chosen actor's map entry with `table: self.table.update(x, Second)`.
* Add that actor to a set with `group: self.group | {x}`.
* Assign an enum literal with `mode: RightSide`.
* Assign a bounded integer with `bit: 0` or `bit: 1`.

Only moves with an actor parameter may write the map or add to a set.
Use a single vertical bar for set union and a double bar for logical OR.

Define `action next(self) -> State { DISPATCH }` after the moves. Use
the following forms, substituting the names of your moves. Each branch
chooses at most one actor. Pass the bound actor directly to the move.

```text
branch   ::= any x: Actor { self.move(x) } | self.globalMove()
DISPATCH ::= branch | any { branch, branch, ... }
```

The outer `any` chooses among alternatives without priority. The inner
`any x: Actor` tries all actors. A global branch is optional. Include
every intended move in `next`. Merely declaring a move does not enable it.

## Protocol invariant and strengthening

Write at least one nontrivial safety property. Describe what would go
wrong in a forbidden state, then write a Boolean condition excluding
that state. This is the **protocol invariant**. It should express a
guarantee of the protocol beyond the field types.

A **strengthening** is an additional fact about the states the protocol
can reach. For example, a combination of a control tag and a table entry
might be impossible even though the property alone permits it. Write
the relation that rules out the combination. Add any needed relations
between set membership and other fields explicitly. Enum membership and
integer bounds are handled automatically. For example, to rule out
`Third` at any actor while the mode is `LeftSide`, write
`!(self.mode == LeftSide) || all y: Actor { !(self.table[y] == Third) }`.
Choose facts that follow from your own rules.

```text
fn property(self) -> Bool { CONDITION }
fn strengthening(self) -> Bool { CONDITION }
```

Replace each `CONDITION` with its own expression. Request the property
first, then any strengthening predicates. Each is checked as an ordinary
invariant. To check your work by hand, take their conjunction and ask
three questions.

* Does it hold in `init`?
* Starting from **any** well-typed state satisfying it, does each enabled
  return preserve the entire conjunction, even for an arbitrary actor?
* In every such state, can some actor or global move return? Check the
  one-actor case too. The actor may depend on the state.

If a counterexample to one of the last two checks is unreachable, identify
what prevents it and express that fact as another invariant. Check it
at initialization and after every move as well. No assumptions, proof
hints or separate progress predicate are needed.

## Model and submission

Close the `impl` block. End the file with one model in this entry order.
The **anchor** is the concrete carrier size used for the two paths. Pick
at least two actors, preferably two or three. Labels must use a fresh
stem and consecutive decimal suffixes starting at 1. Reserve that stem
with every positive suffix throughout the file. Use labels only in this
declaration, never in actions or predicates.

```spock
model sample {
    type Actor = {a1, a2};
    init = State::init;
    next = State::next;
    invariants = [State::property, State::strengthening];
}
```

Use the exact names you declared. Omit unused requests and add any
further strengthening predicates in order. Leave deadlock checking on
by default. Do not add other settings.

Send the coordinator two files privately.

* **`variation.spock`** contains the complete source, with no placeholders.
* **`notes.md`** names the model and carrier exactly as spelled, gives the
  anchor size, describes the protocol and the role of each field, and
  explains the property and each strengthening. Give two paths from
  `init` as sequences of move names and actor labels. For each endpoint,
  list all enabled actors and explain why the remaining actors and all
  global moves are blocked. Confirm independent authorship.

The coordinator records the SHA-256 of the original source bytes. Only
the source, model name and carrier go to the checker. The notes are for
independent review. Submit no mutant, proof code, generated files or
strategy settings.
