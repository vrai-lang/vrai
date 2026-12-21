# Static B0 eligibility rule (#605 corpus comparison)

Frozen before any comparison run. It is derived from the B0 fragment definition
(`docs/research/f0029-b0.md`, `B0Source.lean`, `B0Expressions.lean`) and its
grammar exclusions at the frozen candidate cd26ecc94, tree d2a690050f. It reads
the corpus inventories (graph shape) and the bytes of each entry file at the
snapshot revisions. It runs no checker, classifier or verifier and reads no
recorded verdict. `eligibility.py` implements it; `test_eligibility.py` holds
controls built from the disclosed B0 swap example (a control, not a corpus
identity).

An identity (snapshot, entry, model) is B0-eligible exactly when every clause
holds. The first failed clause is reported for each of the 558 identities.

* G1 The import graph is the entry file alone (no imports), the entry path is
  nonempty, and the model has no base chain.
* G2 The file has exactly three top-level items: one model, one record (struct),
  one impl. Any `type`, `spec`, `enum`, `trait`, `use`, `const` or free `fn`
  excludes.
* G3 The model is inline and unbased, named as the selected model; model and
  record names are valid identifiers (ASCII, not a keyword, not a lone
  underscore), differ, and the record is not Self, Bool, Int, Nat, Map, Set,
  Seq or Option. Predicate names are not Some or None.
* G4 The record has no type parameters or derive and at least one field; field
  names are valid and distinct; every field has type Bool (G4-field-type).
* G5 The impl is inherent for the record, without generics or trait; member
  names are valid and distinct, and each member is an `fn` or `action`.
* G6 The model sets exactly init, next, invariants, deadlock in that order.
  init and next are Record::member and differ. invariants is a nonempty
  sequence of Record::member naming existing Boolean methods. deadlock is
  false.
* G7 The init member is an action with no receiver; the next member is an
  action taking self by value; both return the record, with no parameters,
  type parameters or spec marker. Every other member is an `fn` taking self by
  value, returning Bool, with the same restrictions.
* G8 The init and next bodies are one record construction, by record name or
  Self, giving each field exactly once with no spread or shorthand. Init values
  are Boolean literals only.
* G9 Next values and each predicate body are Reads: true, false, self.field
  (an existing field), negation, conjunction and parentheses. Nothing else.

Deliberately not part of the rule (decided by the installed route at run time
and reported there as exclusions or refusals): the resource limits, span-key
collisions, packet depth, and the expectation-context refinements for
conjunction operands. Where the text is ambiguous the rule admits.
