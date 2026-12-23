# Integrated safety census with scalar dispatch

The [unified census](../unified/) supersedes this historical measurement.
The current integrated recipe proves V2 safety through [Promote](Promote.lean)
and audits the correspondence dependency for each success. The historical
table below describes the pre-correspondence run.

The [adapter](Integrated.lean) feeds the exact selection through
`Frontend.pipeline`. Multi-file graphs and units with imports or Spec
declarations use the module resolver. For single units without those
declarations the module stage is identity. A linker failure is final.
The linker expands inheritance during spec resolution. The models stage
then sees a flat selection on that path. For ordinary units it resolves
inheritance itself. Both paths use Rust's fixed-declaration policy and
pass the full `Composition.flatten` to admission. Using `frameGraph`
would bypass metadata validation.

The statement `Frontend.Integrated.Safe` binds the decoded input, model,
successful pipeline and safety of its projected graph. The canonical
theorem recovers the linking and model composition equations and
`Frontend.ViewSafe` on the complete canonical selection. Existing admission
proofs cover every reachable state. Exclusions keep canonical indices
in [the results](integrated.tsv). An excluded step or temporal request
gets no verdict. The proof uses no fairness hypothesis, symmetry reduction,
candidate hints or expectation. No correspondence to Rust lowering or
installed certification is asserted.

The two-file [control](IntegrationControls.lean) checks parameter passing,
initialization, inheritance of fairness and a temporal request, and refusal
of a grandchild with an inherited constraint. These are runtime checks.
Lean 4.37 can evaluate the fixture but kernel reduction gets stuck in the
linker on string operations. Minimal examples include reduction by rfl of
`"origin".splitOn "::" = ["origin"]` and `"origin".contains '/' = false`.
No imported or Spec-dependent model reached tuple extraction admission.
All 24 attempts start with a kernel check of admission on the original
export. Seven successes use the existing integrated safety theorem.

## Scalar dispatch and the statement boundary

The frozen source evaluator has no match case. For the other 16 successes
[the theorem](Attempt.lean.in) binds the integrated read to
[Dispatch.Safety](../../../generic/TupleEnumProof.lean). This proves
`SourceSem.Safe` on a graph with the selected match elaborated to ordered
equality tests. There is no equivalence theorem for a raw match or Rust
execution. The canonical safety proof count stays at seven.

[Extraction](../../../generic/TupleEnum.lean) requires a single Bool,
checked Int or nullary variant field (up to 32 constructors), distinct
typed patterns and either complete coverage or a final wildcard.
Choices and positional calls expand with a depth budget of 32. The kernel
checks every start and equates the raw step on a symbolic field value to
the ordered plan, including duplicates, disabled alternatives and the
fault flag. Induction checks field validity, absence of faults and gaps,
and progress when deadlock checking is enabled. These 16 inputs have no
state predicates. No result establishes a temporal or fairness request.

Of 23 proofs, four canonical proofs and one elaborated proof (plant) have
no exclusions. One canonical proof excludes only an inductive hint. The
other 17 are state-only projections (two canonical, 15 elaborated).
The table records the exact exclusions separately from the proof input.

[Controls](../../../generic/TupleEnumControls.lean) prove direct Bool and
constructor comparisons on unmodified synthetic inputs. Six negative
groups check invalid scalar encodings, a duplicate arm leaving a constructor
uncovered, an omitted alternative, a disabled guard treated as enabled,
reversed alternatives and a fault alongside a successful alternative.

## Counts

The 166 source and graph hashes and 294 ordered identities match the
[frozen inventory](../../../census/). All 50 integrated loads survive.

| Stage | Integrated at 96e819429 | With scalar dispatch |
| --- | ---: | ---: |
| Loaded with starts | 50 | 50 |
| Extraction admitted | 8 | 24 |
| Canonical safety | 7 | 7 |
| Elaborated safety | 0 | 16 |
| Unsupported | 286 | 270 |
| Induction unresolved before replay | 1 | 1 |
| Independently replayed violations | 1 | 1 |
| Still unresolved after replay | 0 | 0 |
| Resource-limited | 0 | 0 |

The 270 unsupported identities split into 119 frontend refusals, 125
load gaps and 26 extraction refusals. [Scan](Scan.lean) retains the
original tuple and map diagnostics after all strategies refuse.
Dispatch covers 12 of the 24 field targets and all four fair_recovery
identities. Six remaining field targets have multiple fields
(history_idioms and pcr_clean), five use random actions (retry_delivery
and retrying_delivery), and ab_correctness uses a Bit range alias with
atom fields. Neither corpus Bool target proved.

Only lost_unit failed induction. Its two arithmetic subgoals did not
close. The independent [kernel replay](Replay.lean) checks the original
stock export, the successful integrated read and the trace from (2,0)
through (1,1) to (1,0). The first invariant fails at slot 0. The report
checks byte equality of the two input files and requires an audited replay
before changing the final outcome. The induction column preserves the
failed attempt. No reachable-state enumeration is used.

## Reproduction

Use this directory's `just cold OUT LANE LEAN DUMP` with a fresh private
absolute output path, the Lean guard, Lean 4.37.0 and
ast_dump. Alternatively use `just run OUT LANE LEAN DUMP` with an existing
map-induction build of the same base. This measurement reused the
compiled dependencies from 96e819429, built the three new modules and
reran the corpus, replay and audit. The original
admission-only recipe still selects its own templates.

The raw induction table is models.tsv in OUT. The joined report is
integrated.tsv. Model*.log records tactic timing, Replay.log records
the independent witness and Audit.log checks standard axioms and both
legacy dependency closures. Timings are single observations.

## Recorded run at 2029b356e

All 50 audited roots used only propext, Classical.choice and Quot.sound.
Both legacy dependency counts were zero for every root. The seven canonical
proofs had 1126 imports each. Each dispatch proof had 6840 constants and
1128 imports.

The integrated [selector](Strategy.lean) now chooses the statement before
proof search. A repeat run matched all 294 rows apart from timings, with
1129 imports per safety proof and the same axiom and legacy checks.

| Identity | Induction | Input | ms | Excluded entries | Replay ms |
| --- | --- | --- | ---: | --- | ---: |
| lease_deadline::two_changes | proved | dispatch | 1060 | properties@2 | - |
| lease_deadline::one_change | proved | dispatch | 1105 | properties@2,expect@3 | - |
| recovery_routes::every_site_recoverable | proved | dispatch | 973 | properties@2 | - |
| recovery_routes::can_wait_forever | proved | dispatch | 1054 | properties@2 | - |
| recovery_routes::recovery_not_inevitable | proved | dispatch | 1127 | properties@2,expect@3 | - |
| signed_release::reviewed_release | proved | dispatch | 1059 | properties@3 | - |
| signed_release::unsigned_release | proved | dispatch | 1428 | properties@3,expect@4 | - |
| stock_ledger::conserved | proved | canonical | 4100 | inductive@6 | - |
| stock_ledger::lost_unit | unresolved | - | 15010 | inductive@6,expect@8 | 880 |
| asynch_interface::three_data | proved | canonical | 5057 | - | - |
| fair_recovery::plant | proved | dispatch | 980 | - | - |
| fair_recovery::ordinary | proved | dispatch | 876 | properties@3 | - |
| fair_recovery::fair | proved | dispatch | 1026 | fairness@3,properties@4 | - |
| fair_recovery::unfair_parking | proved | dispatch | 902 | fairness@3,properties@4,expect@5 | - |
| hour_clock::hc | proved | canonical | 2674 | - | - |
| hour_clock::hc2 | proved | canonical | 2631 | step_properties@2 | - |
| hour_clock::live | proved | canonical | 3225 | fairness@2,properties@3 | - |
| recovery_choices::recoverable | proved | dispatch | 1535 | properties@3 | - |
| recovery_choices::no_rollback | proved | dispatch | 1279 | properties@3,expect@5 | - |
| recovery_choices::may_retry_forever | proved | dispatch | 1399 | properties@3,expect@5 | - |
| shipping_history::signed_orders | proved | dispatch | 1216 | properties@3 | - |
| shipping_history::missing_signoff | proved | dispatch | 1329 | properties@3,expect@5 | - |
| tcommit::three_rms | proved | canonical | 5174 | - | - |
| two_phase_handshake::mc | proved | canonical | 3205 | - | - |

## First refusal by stage

| Stage | Reason | Identities |
| --- | --- | ---: |
| Frontend | restricted: constraints | 34 |
| Frontend | restricted: terminal | 19 |
| Frontend | unresolved model entry | 13 |
| Frontend | invalid or unsupported: fairness | 11 |
| Frontend | invalid or unsupported: step_properties | 10 |
| Frontend | modules: unsupported destructuring | 5 |
| Frontend | modules: unsupported declaration | 4 |
| Frontend | modules: duplicate declaration | 4 |
| Frontend | modules: unresolved name None | 3 |
| Frontend | modules: unresolved name Valid | 3 |
| Frontend | modules: unresolved name I | 2 |
| Frontend | modules: unresolved name L0 | 2 |
| Frontend | modules: unresolved name Hot | 2 |
| Frontend | modules: unresolved name B1 | 1 |
| Frontend | modules: unresolved name Arbitrary | 1 |
| Frontend | models: F0.Models.Error.missingConst | 1 |
| Frontend | modules: unresolved name Black | 1 |
| Frontend | modules: wrong declaration kind Node | 1 |
| Frontend | modules: wrong declaration kind Acceptor | 1 |
| Frontend | modules: unresolved name Phantom | 1 |
| Load | construct: record type | 38 |
| Load | construct: expression | 28 |
| Load | construct: range bounds | 28 |
| Load | construct: method | 8 |
| Load | frame: init | 7 |
| Load | construct: call | 4 |
| Load | name: None | 3 |
| Load | construct: Nat constant | 2 |
| Load | frame: value shape | 2 |
| Load | frame: declaration | 2 |
| Load | construct: union | 1 |
| Load | construct: set element | 1 |
| Load | construct: destination type | 1 |
| Extraction | tuple: field Map / map: schema | 9 |
| Extraction | tuple: field Stage / map: schema | 5 |
| Extraction | tuple: field Status / map: schema | 3 |
| Extraction | tuple: field Seq / map: schema | 2 |
| Extraction | tuple: field Set / map: schema | 2 |
| Extraction | tuple: field Bool / map: schema | 2 |
| Extraction | tuple: field Bit / map: schema | 1 |
| Extraction | tuple: choice arm with local / map: schema | 1 |
| Extraction | tuple: field Tee / map: schema | 1 |
