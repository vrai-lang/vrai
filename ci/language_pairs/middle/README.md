# Sequence, operator and model diagnostics

These are the middle 45 unfilled rows of the [catalog](../../language_coverage/catalog.tsv)
at `b56e66fbb1` (rows 46 through 90 after removing exclusions and registered pairs).
[Pairs](pairs.tsv) lists the ID, source file stem and model prefix in catalog order.
The fixtures exercise the experimental source checker under the same flags as
the matrix. This suite is outside the snapshot and makes no coverage or proof claim.
The [matrix](../../language_coverage/expansion.py) measures ten of the sequence and
range fixtures by itself. The operators have their own fixtures there.

Run `just probe` here on a Linux proof runner, or select IDs, for example
`just probe BinaryOp.Subset method.seq.find`. Only the source and model go to
the checker. The probes use the matrix collector and receipt checks for
accepted sources. A lowering error prevents collection, so the atom pattern
probe checks the refusal on both CLIs directly. The recipe exits nonzero
after reporting all rejected receipts.
A successful diagnostic run gives no matrix credit.

## What should change

Most pairs keep one invariant and replace a toggle between 0 and 1 with a jump
from 0 to 2. The invariant must hold at 0 and 1 and fail at 2. For example,
the search in `find_first` returns `Some(3)` on both toggle states. At 2 the earlier match wins,
even though 3 still satisfies the predicate. `protect_last` writes an in-bounds
index in every state and changes the protected element only at 2.

- `ModelEntry.Atoms` changes the number of nodes assigned by the model.
  The next state reads that cardinality.
- `ModelEntry.Type` binds the same effect to two implementations. The next
  state reads 1 or 2 from the selected implementation.
- `ModelEntry.Refines` uses the identity map. The abstract toggle cannot
  match the jump, even with stuttering. There is no auxiliary invariant.
- `expect.deadlock` keeps the deadlock expectation on both sides. The toggle
  stays enabled and the other action stops at 2. Ordinary Spock exits 1 for
  the healthy model and 0 for the deadlocked model because it grades the
  expectation. The raw outcomes determine the suffixes.

- `try-in-expression` checks [a fallible right operand](nested_try.spock).
  The reader now handles `Ok(1 + read(n)?)`. The toggle must verify and
  the jump must violate `State::added` at 2. A refusal fails the probe.

## Source refusal

- `just probe Pattern.Atom` runs [the qualified arm](atom_pattern.spock)
  with `chosen` bound first to red and then to blue. Both ordinary runs exit
  150 with “Color::red isn't a constructor of `Color`”. The experimental
  CLI exits 15 with the same engine refusal before verification. A bare
  `red` in this pattern would introduce a binding and accept both colors.

## Receipt controls

Run `just receipts` here to replay the saved positive and negative examples. Each record includes
the source digest, ordinary outcome, checker response and attempts. Mutations
test the statement, target, occurrence, route and audit independently. This
recipe needs neither a checker build nor a matrix update.

The original run had 13 rejected receipts across seven pairs. To repeat
the live comparison, run
`just probe ModelEntry.Type ModelEntry.Refines method.seq.all method.seq.any method.seq.fold method.seq.map expect.deadlock`.
The live callback comparison needs the generated declarations from #1576.
The saved controls exercise both callback outcomes with that schema. On
the older schema they require rejection of the unsupported field.

- [Binding](binding.spock) requires the local composition claim for One
  and the import claim for Two. The latter must retain the three inherited
  settings after the override. Both require the selected handler at position 0.
- [Refinement](refinement.spock) requires one closed request for `unit` via
  `State::image`. Only a finite refutation at the requested occurrence
  (position 2, index 0) can use the `map` audit. Successful refinements
  and ordinary invariants require a final proof on the route identified by
  the engine and invariant source. A later contradictory verdict fails.
- [All](seq_all.spock), [any](seq_any.spock), [fold](seq_fold.spock) and
  [map](seq_map.spock) require composition evidence for one callback each.
  Only fold needs a fold helper. The eight original empty reports still fail.
- [Deadlock](deadlock.spock) requires a plain source claim and the exact
  omitted deadlock expectation at position 3. A projected proposal may
  precede the final `whole` audit only if both report the same projection.
  The two-state refutation requires `spans`.

These checks apply only to the paired diagnostics. They grant no matrix credit.
