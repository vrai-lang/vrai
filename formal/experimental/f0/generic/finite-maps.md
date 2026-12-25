# #557 finite map induction

Run the [finite-maps recipe](../justfile) with a fresh output directory,
the lane guard, Lean 4.37.0 and the AST dumper. It builds the 54 existing
modules, exports [tcommit](../../../../spock/specs/tcommit.spock) unchanged
and checks three additional modules. The export remains outside Lean.

## What passed

[TupleMap](TupleMap.lean) is an additive tuple front end for one total map
from a finite atom type to nullary variants. Each domain has 1–32 members.
Columns follow source binder order. The reader retains 1–32 loaded starts,
checks the complete key vector and constructor tags, and requires exact
round-trip equality of the whole ordered start list. The source loader
evaluates the comprehension. No reachable states are enumerated.

* `columns` proves the source lookup and replacement equations by induction
  on list structure. `get_put` and `preserve` connect a checked atom key to
  one functional tuple update with valid ordinals.
* `store` extracts an equality guard and a single update from a method with
  one key parameter. `Store.bridge` compares the source guard and record
  expression separately with the proposed tuple writes. This checks even
  the disabled case without asserting that it produces a successor.
* Assembly rechecks every stored constructor. `finish_ok` discharges this
  using ordinal bounds and a check of each constructor declaration.
  `Store.sound` then gives a defined guard and valid output on any valid row.

[TupleMapProbe](TupleMapProbe.lean) checks the sole all-Working start,
including the actual predicate verdict, and the open equations for
`prepare` at all three keys. Its three controls cover malformed inputs
(out-of-range key, foreign domain, invalid constructor, truncated map),
an extracted write changed to Aborted, and a synthetic Aborted/Working/Committed
row rejected by the real predicate. No reachability claim follows from that row.
[TupleMapAudit](TupleMapAudit.lean) checks 14 transitive axiom closures.

## CP3–4 source induction

Run the [map-induction recipe](../justfile) to build the CP2 probes and five
additional modules. The [census](../census/README.md) uses the same strategy
with fresh quoted inputs. The CP2 probe still tests the original integer
and atom reader in isolation. Importing [MapDischarge](MapDischarge.lean)
adds the map fallback to `prove_tuple`. The private contract keeps its
original imports. The intended consumer is the certification driver's
experimental safety strategy, pending reviewed map admission and statement
binding. This pilot creates no receipt.

[MapRead](MapRead.lean) handles one requested exclusion over ordered key
pairs and requires deadlock checking to be off. A typed key choice wraps
a choice of one-argument methods. Methods contain either a single guarded
store or a choice of guarded stores. Local guards compare a cell with a
constructor or test membership in a constant set. An optional helper
requires every cell to differ from a constructor or equal one of two
constructors. The reader resolves field names, binders, calls and literals
from the source. Its output alone establishes no safety result.

`Plan.source` checks the entire predicate list and raw source step on open
tuple columns by definitional equality. This covers argument binding,
short-circuit evaluation, disabled arms, faults, gaps, order and duplicates.
[MapProof](MapProof.lean) proves that valid rows yield defined guards and
fault-free runs. The proof uses `F0.safe` with the requested exclusion and
the map representation invariant. It requires exact initialization and
proves all emitted rows satisfy the invariant before deduplication.

For each ordered pair mentioning the written key, `Arm.check` must exclude
one side of the forbidden pair. The new constructor can exclude a value
on the written key. A universal helper can exclude one on an unchanged
key. This sufficient test may fail on safe models. The `unaffected` lemma
transfers all other pairs from the old row.

[MapPilot](MapPilot.lean) proves source safety for unchanged
`tcommit.spock::three_rms` with no supplied strengthening. Its coverage
theorem counts three keys times three stores times five affected pairs,
giving 45 preservation checks. The other 36 follow from `unaffected`.
No proof rule depends on the model, method names or number of managers.

* Removing the second nested alternative leaves the smaller plan's checks
  true but breaks raw step equality at the initial row.
* Removing the universal guard on abort in a scratch export preserves
  source agreement but fails preservation. The kernel checks a five-step
  violation of slot zero and rejects that trace on the original graph.

[MapAudit](MapAudit.lean) checks 11 additional transitive axiom closures.
