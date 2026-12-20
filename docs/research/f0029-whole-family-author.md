# Independent Spock family challenge (#576), revision 1

Design a protocol that is safe for every positive number of actors.
Supply two complete UTF-8 Spock files, the selected model name and the
atom type to vary. The second file should change one transition so that
a requested safety property fails after at least one step at the size
declared in the file. Keep the initial state, declarations, requests
and model settings identical. Both files must parse and type-check.

Choose a new protocol **and** a new state layout. Avoid publication or
registration of completed work, transaction commit, voting on a common
decision and renamed versions of these. A per-actor map alone, a map
with just a set of actors or one bounded flag, and the combination of
a manager map, decision, votes and messages are existing layouts.
Changing names or adding an unused field does not count. Give each
field a role in the protocol.

## File and state

Use one file per version. In order, declare one atom type, finite
enumerations, one `struct State`, one `impl State` and one model. Use
distinct, unqualified names. In the grammar below `A` is your atom
type, `E` an enumeration, `x` a bound actor and `Tag` a constructor
of the appropriate enumeration. Choose your own identifiers.

* Declare the carrier with `type A;` and enumerations with
  `type E = | First | Second` and optionally more alternatives. Use
  nullary constructors with distinct names.
* The first field is a total `Map<A, E>`. Follow it with one or more
  fields of enumeration type, `Set<A>`, or `0..=1`. You may combine
  these and have multiple fields of a kind. Use a single map.
* Define `action init() -> State` with one complete `State { ... }`
  record in field order. Initialize the map uniformly with
  `{ x -> Tag for x: A }`. Use enumeration literals, empty sets
  `{}` and in-range integer literals for the remaining fields.

## Moves and predicates

Define moves as `action move(self, x: A) -> State` or
`action move(self) -> State`. Each body has exactly one
`require condition;` followed by `Self { ..self, field: value, ... }`.
List changed fields once, in declaration order. Omitted fields retain
their values. All expressions read the incoming state.

| Field | Permitted write |
| --- | --- |
| Map | `self.table.update(x, Tag)` at the chosen actor |
| Actor set | `self.group \| {x}` for the chosen actor |
| Enumeration | A constructor literal |
| Bounded integer | `0` or `1` |

Define `action next(self) -> State` by composing the following forms.
Calls are to your moves. Each choice branch has at most one actor
draw. A move with an actor argument takes that bound variable directly.

```text
dispatch  ::= self.move() | self.move(x)
            | any x: A { dispatch }
            | any { dispatch, dispatch, ... }
```

Write each invariant as `fn property(self) -> Bool { condition }`.
Use the same language for guards and invariants. Use the actual field
names in place of `table`, `group`, `mode` and `bit`.

```text
condition ::= self.table[x] == Tag | x in self.group
            | self.mode == Tag | self.bit == 0 | self.bit == 1
            | !(condition)
            | (condition && condition) | (condition || condition)
            | all x: A { condition }
```

Use distinct names for nested binders. Keep expressions small. The
reader has a depth budget of 256. Do not use individual atom labels,
size tests, helper calls inside expressions, arithmetic or other
operations outside the grammar.

## Requests

Use this entry order, substituting your own names. Pick a small anchor
size at which the mutant fails. Labels must share a fresh stem followed
by consecutive decimal numbers starting at 1. Reserve that stem with
**every** positive suffix throughout the file.

```spock
model example {
    type A = {a1, a2};
    init = State::init;
    next = State::next;
    invariants = [State::property, State::strengthening];
}
```

Request at least one nontrivial safety property. Include any strengthening
you need as ordinary additional invariants. Together they should hold at
initialization and be preserved by every enabled move from any state
satisfying them. State any needed restrictions on possible field values
explicitly in those predicates. Bounds are checked automatically.
Leave deadlock checking enabled by default. For the supported progress
test, a global move or a move of an arbitrarily fixed actor should
always be available under the invariants. No assumptions, separate proof
hints, parameter assignments or other settings.

## Private submission

Give both original files to the coordinator with the selection, carrier,
which file is safe, a short explanation of the property and the mutant's
expected failing request and path at the anchor. Keep that explanation
private for scoring. Only source and selection go to the checker, plus
the family domain for the safe file. Supply no proof terms, generated
artifacts, strategy choice or repository changes. The coordinator seals
the original file digests before disclosure. Keep the sources and
outcomes private until the implementation and invocation are frozen and
independently reviewed.
