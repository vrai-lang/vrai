# F0 coverage with the Wave 5 profile frozen

The unsigned review profile pins the reader, admission, evaluator and
loader by content, including dependencies of the six-argument claim.
Changing a gap into a value there changes the statement closure. The
original 47-result ledger remains the input to the Wave 5 review recipe.
The separate coverage ledger includes only kernel-checked outcomes of
the same reader on the same graphs.

## Scope and refusal evidence

See [limits.tsv](limits.tsv) for the 35 original projections and the
78 proofs excluding both outcomes. Each projected graph has a proof
that no Full context exists. Thirty have a temporal, step, fairness
or refinement request. Five have only explicitly excluded settings:

* Both museum models request symmetry, and open_door also has expect.
* unchecked_discount has expect.
* Both stock ledger models have inductive, and lost_unit also has expect.

No projection is reclaimable by proof construction alone. Even an
exhaustive check that never uses symmetry cannot erase the request.

The 52 expression refusals are 32 SetOf, seven Map, seven Range, three
Float, two Tuple and one MapOf. The two match refusals fail before
initialization. For 24 of the 28 loaded unsupported jobs, every start
has a gap. None of these 78 jobs can have either a safe closure or a
legal violation trace. A gap is never a counterexample. The remaining
four have clean starts. Exploratory traversal stopping each path at
its first gap found two states and one gap in each ddmin case, 264
states and 120 gaps in Dijkstra three, 1,600 states and 832 gaps in
Dijkstra four. These four observations are not kernel impossibility proofs.

With 82 initialized and at least 24 blocked at every start, at most 58
can yield a verdict. Of those still without Wave 5 results only simple
five can add a Full result. Achieving 16 Full or 65 total requires a
new semantic revision and fresh D1 and human review. Constraints and
terminal restrictions remain deferred.

Since v1.0.1 the reader refuses `two_phase_btm`, which declares `Done` in
three types. That leaves 81 initialized selections and a ceiling of 57. The
ledgers here record the earlier reader. No verdict in them changes. See
[shared names](../../canonical/README.md#shared-names-v101).

## Isolated research

No new expression rule is imported by Canonical. Corpus checks exercise
the first blocked constant in 12 models, typed set binders in four
allocator cases, and the two voucher commit guards in four models.
The carrier accepts only bounded scalar domains. A filter, renamed
variable or extra binder fails closed. Powersets are ordered by size
then lexicographically and charged against the caller's preceding
product. They have a 4,096-combination ceiling.

Further checks cover grouped scalar dispatch in barriers, named
payload binding in lock_hs, positional require-let binding in both
Dijkstra models and observations on the initial queue and register
table in history_read_index and simple_regular. None of these checks
executes the full model. In particular the Result propagation and
guarded destructuring of order_pipeline remain unsupported.

## Reproduction

Use Lean 4.37.0 and the pinned surface exporter. In finite, use
`just coverage OUT LEAN DUMP` with a fresh absolute output path. In
census/unified, use `just coverage INDUCTION OUT DEST` with the audited
Wave 5 induction directory and a new destination. Keep unified.tsv
intact for review. The ordinary canonical and reconcile recipes retain
the original budgets and result policy.

The experimental run allows 1,500 states, 90 seconds for proposals,
200 seconds for single replays and 30 seconds for audits. Previously
resource-limited jobs get higher elaboration depth and untrusted slot
indices. Every index is checked against the exact start or successor.
For closures of 257 through 768 states the replay uses up to 32 parts
of 24 states, each with a 120 second and 4 GiB limit. The composition
theorem requires adjacent slices and the complete witness length.
Proof timing sums kernel checks across parts. Replay timing includes
building their modules. Larger closures retain the single replay cap.

## Local evidence

The [294 selections](coverage.tsv) retain all 47 outcomes and add five
safety proofs. The two ddmin closures have 30 and one state,
real_time_hour_clock has 216, pcr_product has 305, and simple has
723. Only simple is Full. The result is 13 Full (11 safe, two violations)
and 39 Projected (36 safe, three violations). All 23 induction successes
agree with the finite engine. ddmin_protocol exceeded 1,500 states.
two_phase_btm produced a 1,245-state candidate and timed out at replay.
Neither supplies a claim.

The author run compared all 43 common finite library objects byte for
byte, reused the 77 unchanged finite jobs and the existing 23 induction
proofs, and retried all seven resource cases. Proposals were regenerated
separately and compared byte for byte before reusing proof artifacts.
The 321 audited roots comprise 158 finite, 23 induction, 113 limits and
27 isolated fragment checks. No legacy translation or search dependencies
occur. The only axioms observed were propext, Classical.choice and
Quot.sound. These experimental results leave the D1 packet unchanged.
