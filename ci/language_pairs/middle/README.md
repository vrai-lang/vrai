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
probe runs both CLIs directly. The two known refusals below are checked as
refusals. The recipe exits nonzero after reporting all rejected receipts.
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

## Source refusals

- `just probe Pattern.Atom` runs [the qualified arm](atom_pattern.spock)
  with `chosen` bound first to red and then to blue. Both ordinary runs exit
  150 with “Color::red isn't a constructor of `Color`”. The experimental
  CLI exits 15 with the same engine refusal before verification. A bare
  `red` in this pattern would introduce a binding and accept both colors.
- `just probe try-in-expression` isolates [a fallible right operand](nested_try.spock).
  `read` returns `Ok(n)` for 0 and 1 and `Err(2)` for 2. Ordinary Spock
  accepts `added_ok` and reports `State::added` on the 0 to 2 step in
  `added_bad`. Both experimental runs exit 15 with
  `unsupported source: gap: expression at 122`. That byte starts `read(n)?`
  in `Ok(1 + read(n)?)`.

## Receipt reproductions

The raw verdicts match the intended outcomes in these examples. The existing
[validator](../../language_coverage/validate.py) rejects 13 individual results.

- `just probe method.seq.all` isolates [one callback](seq_all.spock).
  On both sides `ComposeStatementV11.Claim` carries empty `generics.copies`
  and `generics.idle` lists. The corpus check reports “a part that says
  nothing”. The isolated [any](seq_any.spock), [fold](seq_fold.spock)
  and [map](seq_map.spock) pairs reproduce the same error.
- `just probe ModelEntry.Refines` reports “audit mismatch” on
  [the jump](refinement.spock). The attempt has one audit and one replay
  on route `map`, outside the routes accepted by the matrix. The failure
  identifies refinement 0 at position 2.
- `just probe ModelEntry.Type` selects [One or Two](binding.spock).
  Both receipts name the selected handler. The positive statement is
  `ComposeStatementV11.Claim` and the negative is `ComposeStatementV11.ImportClaim`.
  The matrix invariant check requires `SourceStatementV11.Claim`.
- `just probe expect.deadlock` returns [a projection and a refutation](deadlock.spock).
  Both results exclude the test expectation at position 3 and carry an
  `omissions` field outside the corpus check's accepted shape.
