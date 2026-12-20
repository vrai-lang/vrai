# G4 M7 · production safety for strengthened prepared.three_rms

[FamilyPreparedSafe](../../formal/experimental/f0029/FamilyPreparedSafe.lean)
proves the following theorem on the selected Surface graph.

```lean
theorem preparedElabSafe (n : Nat) (pos : 0 < n) :
    ElabSafe (Tr.Frontend.tr (graphAt n)) "three_rms"
```

This covers **strengthened `prepared.spock`**.
[The fixture builder](../../formal/experimental/f0029/record_family_cases.py)
retains the declarations, initialization, seven actions and default deadlock
policy of [two_phase.spock](../../spock/specs/two_phase.spock). It adds three
ordinary requested predicates to the original `consistent`. All four are
proved. The theorem does not directly certify the original one-request file.
Changing the size replaces the selected RM labels. `preparedAnchor` proves
equality to the raw graph at three managers, the exact selection, production
acceptance and safety on that graph.

## Production contract

`preparedSlots` fixes the anchor labels to `r1,r2,r3`, identifies the four
names and terms in order and proves that every occurrence index is unchanged.
The production type traversal of this map, tagged coordinator, vote set and
message set emits no range checks. The explicit inductive list is empty.
[slotAgreement](../../formal/experimental/f0029/FamilySlots.lean) covers
present and absent occurrences and evaluation faults on arbitrary inputs.

| Slot | Request | Condition |
|---:|---|---|
| 0 | `consistent` | No manager has aborted while another has committed. |
| 1 | `all_prepared` | A Commit message implies every manager has a recorded vote and a PreparedMsg. |
| 2 | `decision` | The coordinator state and Commit and Abort messages agree. |
| 3 | `votes` | Recorded votes have messages, a PreparedMsg requires Abort or a prepared or committed manager, and a committed manager requires Commit. |

`preparedDeadlockFree` derives a nonempty production successor list at every
reachable state. Stutters count as successors. This is safety with deadlock
checking enabled. There is no fair termination claim.

## What the checker and translator prove

* The existing selection, freshness, checker acceptance, resolution, routing
  and annotation proofs supply the same state to every production component.
  [RequestList](../../formal/experimental/f0029/FamilyRequestList.lean)
  composes the two ordered traversals for names and terms. The assembly from
  `Components` through `trFull`, `accept` and `Frontend.tr` consumes the whole
  list. Publish, bounded publish and tcommit instantiate its singleton case.
* [Values.translate](../../formal/experimental/f0029/FamilyFieldValues.lean)
  and [Values.found](../../formal/experimental/f0029/FamilyFieldSteps.lean)
  check each destination in declaration order. They translate the named
  expression or project the inherited column. [Variant construction](../../formal/experimental/f0029/FamilyVariantTr.lean)
  covers nullary and single-field alternatives including shorthand arguments.
  [plain_record and plain_variant](../../formal/experimental/f0029/FamilyPlainRanges.lean)
  handle records and variants. Initial map construction and the two-binder
  [atPair](../../formal/experimental/f0029/FamilyPairGoal.lean) are shared
  with tcommit. The record initial outcome proof is shared with publish.
* [Arms.cons, nested_choice and global_call](../../formal/experimental/f0029/FamilyDispatchTr.lean)
  compose two global calls followed by a choice over managers and five
  calls per manager. [ordered_eval](../../formal/experimental/f0029/FamilyTemplate.lean)
  relates a flat production list to a right-associated source choice.
  It retains candidate order, duplicates and the fault flag. `readings`
  transports all four quantified and scalar predicates. Agreement holds for **every**
  input value, even if malformed or already violating a request.
* The unchanged `RecordBase` and `RecordStep` generated seven symbolic
  returns and seven preservation obligations. [Outcome transfer](../../formal/experimental/f0029/FamilyOutcomeTransfer.lean)
  and [familyElabSafe](../../formal/experimental/f0029/FamilyElabSafe.lean)
  apply unchanged. No new induction argument or protocol invariant is
  embedded in the production transfer.

## Controls

[The mutant](../../formal/experimental/f0029/FamilyPreparedUnsafe.lean)
removes only the vote conjunct from `tm_commit`. Its own export passes the
same production checker, translator and agreement proofs. `prematureTrace`
starts at the sole initial state with all four readings true. The first
candidate of a fault-free step leaves the three managers working and the
vote set empty, records a positive coordinator decision and posts Commit.
The readings are now true, false, true, true. `prematureUnsafe` proves
`ElabUnsafe` through the actual frontend at this anchor.

[The safe controls](../../formal/experimental/f0029/FamilyPreparedControls.lean)
exclude the same state from reachability. At three managers they check
seven initial successors, three identical stutters after abort and a
malformed record that faults in the action and all four observations.

[The mutation controls](../../formal/experimental/f0029/FamilyPreparedCorruptions.lean)
prove that six changes to the returned model break `OutcomesAgree` at the
anchor. The readings on `prematureState` distinguish dropping, moving,
duplicating or redirecting `all_prepared` to `decision`. Posting Commit on
the abort arm still gives seven successors without a fault. It makes
`decision` false on the first candidate. Disabling deadlock
checking contradicts the selected policy.

## Generation boundary at checkpoint 24

At `17c8a9bfb`, the 24 `FamilyPrepared*.lean` files contain 81 top-level
theorems and 117 top-level `def` declarations. This counts source declarations,
including both controls, without counting macros, structures or abbreviations.

| Work left specific to this input | Theorems | Defs | Evidence available to a generator |
|---|---:|---:|---|
| Layout, lookup, terms and translation | 62 | 104 | Checked fields, tags, resolutions, spans, binders, alternatives and request order |
| Observation and action agreement | 9 | 10 | `checked.proof` emission and preservation, plus translated terms |
| Endpoints, control states and witness | 10 | 3 | Selection and header for endpoints, concrete states for tests |

The proof of the protocol's induction obligations remains generated. The
translation work is still substantial. [recordExpr](../../formal/experimental/f0029/FamilyPreparedTerms.lean)
discharges operator trees and [recordWrites](../../formal/experimental/f0029/FamilyPreparedDecisions.lean)
checks inherited and written fields. Both consume expected terms written
by hand. The next useful step is to synthesize those terms and contexts
from typed expressions and checker annotations, emitting applications of
the same rules. This includes generating the request list and call sites.
Keep the independent anchor and mutant checks as tests of the generator.

The CL-scale prototype at the M5 base `ec41e3544` reported that domain
abstraction plus production alpha-equivalence reduced family theorem
counts from 55 to 47 for tcommit and from 67 to 59 for publish. It checked
the shapes at all sizes before using the fixed-size comparison. Those
are prototype results. M7 does not import that prototype. Here the
evaluation target adds two requirements. Traverse all four observations,
and first justify the change from nested binary to flat choices.
[aeqA](../../formal/Pipeline/Pipeline/Lowering/AEq.lean) compares action
lists structurally. Renaming alone cannot identify these two lists.
`split_outcomes` provides the ordered traversal rule. The earlier
single-request and top-level actor restrictions have been removed for
this family. A new protocol still requires translation work.

## M8.2 integration

The [family gate](../../formal/experimental/f0029/justfile) gives the
dependency order. Use the record induction phases. After `FamilyMapField`,
use the prepared block through `FamilyPreparedQuant`, then the shared
suffix through `FamilySlots` and `FamilyElabSafe`. The positive endpoint
module is `FamilyPreparedSafe`. The separate test modules need no receipt
pins. Check the full imported types of `rawElabSafe`, `preparedElabSafe`
and `preparedSlots`, and audit `preparedAnchor`, `preparedDeadlockFree`
and `slotAgreement`.

| Gate module | Prepared source |
|---|---|
| `FamilyInitialTr` | `FamilyPreparedInit` |
| `FamilyInstance` | `FamilyPreparedDecision` |
| `FamilyChecks` | `FamilyAbsent` |
| `FamilyGoals` | `FamilyPreparedGoals` |
| `ParametricBase`, `ParametricStep` | `RecordBase`, `RecordStep` |

Insert `FamilyGoals` after `FamilyChecks` for all families. The other
three use `FamilyOneGoal`. Tcommit also needs `FamilyManagerMap` before
`FamilyCommitInit`, `FamilyCalls` before `FamilyCommitDispatch` and
`FamilyPairGoal` before `FamilyCommitGoal`. Follow the
[shared evaluation manifest](f0029-family-evaluation.md) for #578. Refresh the shared module
and template pins against the reviewed tree. This branch changes neither
the installed receipt format nor the other lane's manifest.

## Measurements

At `17c8a9bfb`, the prepared build used **145.63 seconds** across 52
modules with dependencies and selection cached. Its 23 prepared-specific
modules used 46.01 seconds and the other 29 used 99.63 seconds.

| Direct Lean work | Modules | Seconds | Peak MB |
|---|---:|---:|---:|
| New or changed reusable rules, outside the safe total | 10 | 8.19 | 1,024 |
| Input through checker annotations | 9 | 59.25 | 2,917 |
| Shared field, choice, initialization, binder and range templates | 8 | 17.62 | 1,305 |
| Requests, layout, values, initialization and ranges | 5 | 6.17 | 1,297 |
| Call sites, dispatch, expressions and actions | 8 | 14.98 | 1,324 |
| Predicate translation and ordered assembly | 4 | 11.55 | 1,326 |
| Observation and successor agreement | 3 | 10.16 | 1,858 |
| Shared production assembly, transfer and slot agreement | 9 | 17.49 | 1,305 |
| Record induction and shared safety endpoint | 3 | 5.27 | 1,312 |
| Named endpoint and controls | 3 | 3.13 | 1,280 |
| Separate premature build through unsafety | 48 | 139.92 | 2,844 |

Each row sums one successful direct `lane_lean.py` run per module, Lean
4.37.0 with one thread and warnings as errors. Peak is the maximum single
process in decimal MB. Times exclude retries, scheduling, installation and
CLI runs. The two builds printed 87 and 81 axiom reports, respectively.
All used only `propext`, `Classical.choice` and `Quot.sound`.

The host checks are `experimental-record-check`, `experimental-family-passes`
and `experimental-prepared-test`. The last includes earlier controls, checks
both exported graphs and requires a verified two-state finite violation of
occurrence 1 at slot 1. The family attempt on premature should remain
inconclusive. The installed experimental induction receipt and the production
theorem are distinct evidence. Host acceptance, independent review, M8.2
receipt integration, [SI-05](https://github.com/vrai-lang/vrai/issues/551),
F0028, the production differential and human review remain separate. No
signed claim changes.
