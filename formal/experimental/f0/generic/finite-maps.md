# #557 finite maps, CP2 stop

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

## What remains

The direct `prove_tuple` attempt on `three_rms` is **unsupported**.
`boundary` checks that the ordinary reader rejects the map schema, the new
prefix succeeds, and the existing request and action readers each fail
independently for every layout. The prefix does not issue a safety theorem.

1. Compile the pairwise `all` in `consistent` (lines 47–49), including
   Boolean negation and indexed constructor equality. Check ordered,
   short-circuit predicate evaluation against the source.
2. Compose the quantified and nested choices and parameterized calls
   (lines 25–45), including both `decide` stores, membership and the two
   quantified helpers (lines 17–23). Preserve disabled branches, fault
   behavior and raw step order before deduplication.
3. Lift the map layout through the tuple induction bridge and discharge
   consistency preservation per enabled store. Preparing introduces neither
   conflicting value. Committing requires no Aborted cell and aborting
   requires no Committed cell. This suggests the requested invariant alone
   suffices. Deadlock checking is disabled in the model.

Estimated proof work for this fixture is nine ordered predicate pairs and
nine guarded store instances (three keys times three arms). A direct
preservation expansion gives 81 pair checks. Four pairs per store are
untouched, leaving 45 checks involving the written key after reuse.
These are structural estimates, not measured solver costs. The main
uncertainty is kernel reduction of nested source choices and helper calls.
The certification driver's experimental safety strategy would need a
complete checked source bridge and reviewed map admission before use.
The current census, private contract and driver remain unchanged.
