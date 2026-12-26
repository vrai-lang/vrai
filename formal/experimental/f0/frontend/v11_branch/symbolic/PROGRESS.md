# Progress without a state graph (experimental)

The [existing branching reader](../V11Branch.lean) can decide properties on a
small graph. The experiment here uses the same `SafeW` and `ViolationW` statements
for a single question, with a different check. The intended consumer is the
experimental source driver when the finite search reaches its state limit.
The installed CLI and automatic totals are unchanged.

For `potentially_always(p)`, use the states where `p` holds. For `inevitably(p)`
or `within(k) { inevitably(p) }`, use those where it fails. The symbolic
evaluator checks every state in the record shape, with fresh integer cells
and splits on guards and finite fields. It verifies safety, closure of the
shape under transitions and that `p` has a value throughout.

[BranchRegion.lean](BranchRegion.lean) checks that each state in the selected
region has one of two ways to continue.

* If no edge changes the state, the run can stay there.
* Otherwise some changing edge must stay inside the region. A self-loop beside
  an exit does not suffice.

`Program.stays` then gives a progressing run inside the region. Persistence
requires every start in the region. To refute inevitability, one such start
suffices, even for a deadline. In both cases a failed check gives no verdict.

[RegionCheck.lean](RegionCheck.lean) derives field domains from the source
signature, binds the property to its occurrence and discharges the earlier
safety claims. The reader must select just one branching question. It checks
a single state predicate in the forms above. This check leaves bounded state
types, invariant slots, constraints, step properties and refinements open.
As for the [fair check](README.md), the proof concerns the exported graph.
Correspondence to Spock is tested separately.

## Running the experiment

Use the same shared library and arguments as [the fair recipes](README.md).
`just progress` replays one entry and model. `just progress-proofs` replays
the examples and controls with fresh output. `just progress-engine` takes the
Spock binary and compares the same questions.

The corpus examples are `recovery_routes::can_wait_forever`,
`recovery_routes::recovery_not_inevitable` and
`recovery_choices::may_retry_forever`. The finite reader already covers
these. The [independent example](progress.spock) makes a changing cycle
through a counter with an optional exit. Controls replace the cycle by a
self-loop next to an exit, remove all exits, and vary the set of starts.
The checker uses no model names, external invariants or expected answers.
