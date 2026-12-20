# Independent Spock family challenge, round two

Work privately from this sheet and your assigned letter alone. Design an
original small protocol. Do not consult the other author, repository,
examples, previous submissions or proof machinery. Do not run a checker
or tune against feedback. Submit ordinary source and your reasoning.
The first submission is final.

## Task

Write a protocol that works for **every positive number of actors**,
including one. Its concrete instance, the **anchor**, has two actors.
Give the protocol a meaningful safety property and a separate strengthening.
A strengthening expresses an additional fact about reachable states that
helps show why every move preserves safety. Both are checked invariants.
Give each field a purpose. Do not use tautologies, duplicate predicates
or an unconditional idle move to satisfy a requirement.

* **A, state-dependent progress.** Use a table and enum fields, without
  set fields. Give paths from initialization to two states of the anchor.
  At each endpoint list every actor for which any move is enabled.
  Both sets must be nonempty and their intersection empty. Count a move
  even if it returns an unchanged state. An enabled global move counts
  for every actor, so it must be disabled at both endpoints. Explain why
  all other alternatives are disabled. Different actors on two chosen
  paths alone do not demonstrate this property.
* **B, collective reasoning.** Use a table and at least one set of actors.
  Add an actor by singleton union. Make membership in that set affect
  which transitions are possible. Relate membership to other state in
  a universally quantified invariant or strengthening. Give a reachable
  example of an insertion changing a membership test and explain the
  guard and safety argument that depend on it. Choose your own protocol
  and transition structure. An unused history field is insufficient.

For either letter, change one local part of one move to create a reachable
user invariant violation at the anchor. Predict the violation independently.
Keep initialization, dispatcher, data declarations, predicates, requests,
model name and policy identical. The mutant must still be well typed.
A fault, deadlock or failure to find a proof does not count.

## Source grammar

Use a single UTF-8 file for each version. The following is the complete
round subset. The fragments show spelling and order. Substitute consistent
identifiers and supply your own conditions and moves. Use simple ASCII
identifiers beginning with a letter, with no keywords as names. Keep
`State`, `Self`, `self`, `init` and `next` as shown.

1. Declare exactly one unsized actor type, then one or more finite enums.
   Each enum has at least two globally distinct bare tags, without payloads.
2. Declare one record. Its first field is the only map, total on actors
   with enum values. Add one or more enum or actor-set fields according
   to your letter. Omit the set for A.
3. Write a single `impl State` with initialization first, then moves,
   dispatcher and Boolean methods. End with one inline model.

```spock
type Actor;
type Mark = | First | Second | Third
type Mode = | LeftSide | RightSide
struct State {
    table: Map<Actor, Mark>,
    mode: Mode,
    group: Set<Actor>,
}
```

Start the implementation with `impl State {`. Initialization has no
receiver or parameters. Return one complete literal in field order.
Use a uniform map comprehension over the carrier, bare tags and empty sets.

```spock
action init() -> State {
    State { table: { x -> First for x: Actor }, mode: LeftSide, group: {} }
}
```

Use the following conditions in guards and predicates. Here `x` is an
actor parameter or bound variable. Use the tag for the field's own enum.
The vertical bar between alternatives below is grammar notation.

```text
condition ::= self.table[x] == Tag
            | self.mode == ModeTag
            | x in self.group
            | !(condition)
            | (condition && condition)
            | (condition || condition)
            | all y: Actor { local_condition }
```

A local condition uses the same forms except for further quantifiers.
Use a fresh binder and the whole actor type, one binder per quantifier.
Sibling quantifiers are allowed. Parenthesize compound tests. Spell
implication as `!(P) || Q`. Keep expressions short. The expression reader
has a depth budget of 256 and deeply nested input can fail earlier.

Each named move has one of these signatures. Use **one** `require`
and a spread return. Replace the uppercase placeholders.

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

A false guard disables the move. Write one or more fields once each in
declaration order, separated by commas. The writes read the old state
and take effect together. Omitted fields keep their values.

* A map write has the form `table: self.table.update(x, Second)`.
  Write at most one cell, at the move's actor argument, using a bare tag.
* Assign enum fields by bare tags, as in `mode: RightSide`.
* For B use `group: self.group | {x}` to insert the move's actor.
  Singleton replacement `group: {x}` and copying `group: self.group`
  are also allowed. Only actor moves may write a table cell or a singleton.
  A single bar denotes union. A double bar denotes logical OR.

Define `next` with one outer `any` list of at least two alternatives.
Include each move once. An actor branch tries every actor and calls the
move with that actor directly. Global branches are optional. Alternatives
have no priority. A call returns a successor only when its guard holds.

```spock
action next(self) -> State {
    any { any x: Actor { self.move(x) }, self.globalMove() }
}
```

After `next`, use receiver-only Boolean methods with one expression each.
Write at least two distinct methods in request order, the main property
followed by one or more strengthenings. Close the implementation.

```text
fn property(self) -> Bool { CONDITION }
fn strengthening(self) -> Bool { CONDITION }
}
```

End with exactly these model entries in this order. Substitute your
model and carrier names, labels and predicate names. Give the two labels
a fresh common stem with suffixes 1 and 2. Reserve the stem with **every**
positive decimal suffix throughout the file, including parameters.
Never refer to an actor label in an expression. Keep deadlock checking
on, either by default or with a final `deadlock = true;` entry.

```spock
model sample {
    type Actor = {a1, a2};
    init = State::init;
    next = State::next;
    invariants = [State::property, State::strengthening];
}
```

No other constructs are in scope. In particular, avoid extra model settings,
imports, traits, specs, free functions, type aliases, bounds, numeric or
Boolean fields, multiple tables, local bindings, helper calls, branching
inside moves, comparisons between reads, `!=`, existential or restricted
quantifiers, nested dispatch lists, set clearing and other set operators.
A permitted expression can still leave a proof obligation open.

## What to submit privately to the coordinator

* `safe.spock` and `mutant.spock` are complete original source files.
* `explanation.md` states your letter, model and actor type, the labels,
  purpose of each field, the protocol and your distinguishing evidence.
  Explain why initialization satisfies every predicate, why all enabled
  moves preserve their conjunction, why evaluation cannot fault and why
  some move is always enabled. Check the one-actor case. Consider arbitrary
  states satisfying your predicates, including unreachable combinations.
  Strengthen the predicates if those combinations block your argument.
* In that explanation identify the exact edit and why it is minimal.
  Give an ordered path from initialization to a changed state at which a
  named predicate first fails. Predict the qualified name and zero-based
  position in the invariant list. Show the intermediate states, move names
  and actor choices. Explain why the earlier states are safe and the
  endpoint fails that predicate. Confirm independent authorship.

Submit no code for the checker, proof terms, generated data or strategy
settings. You will receive no feedback before both submissions are sealed.
