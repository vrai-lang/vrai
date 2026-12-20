# Independent model variations for #587

Provide complete UTF-8 Spock files, each with its selected model name.
Vary initialization and predicates independently. Keep the next action
simple. Supply only source and selection to the generator. No Lean,
expected translations or proof hints are needed.

The following subset keeps the challenge focused on initialization and
predicate preservation.

* Use one file with one atom type, a nonempty `State` record, one
  `impl State` and a model. Use consecutive labels such as `w1, w2`
  starting at one, with a stem distinct from declaration names. Avoid
  referring to individual labels in declaration bodies.
* State fields can include booleans, a small inclusive integer range
  and a map from the atom type to booleans. A range generates a check
  automatically. Do not manually add that check to the invariant list.
* For the nonempty, fault-free initialization test, use complete records
  of literals and constant map comprehensions. Ordered `any` arms can
  return distinct or repeated records. For a separate fault-preservation
  test, an expression can overflow checked signed 64-bit arithmetic.
* A receiver action can return `self`, and `next(self)` can dispatch to
  that action. Invariants are parameterless boolean methods on `self`.
  Assumptions are parameterless boolean free functions declared before
  the implementation. They may be false or fault. Preservation does
  not require a safe model.
* Model entries appear in order. Give the atom labels, `init`, `next`,
  optional `assumptions`, `invariants` and optional `deadlock`. Use
  `State::` references for actions and invariants, bare names for
  assumptions. Lists may repeat references. Omitted deadlock policy
  defaults to enabled. Leave out parameter assignments and induction hints.

Keep the declaration bodies and observed outcomes private until the
coordinator has the frozen implementation and the original file digests.
