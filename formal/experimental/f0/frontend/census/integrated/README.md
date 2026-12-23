# Integrated safety census, CP3–4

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
All eight induction attempts use the original exported graph, including
successful admission as an explicit kernel obligation.

## Counts

The 166 source and graph hashes and 294 ordered identities match the
[frozen inventory](../../../census/). All nine previous loads survive.
The 41 additional loads came from model base (19), model entry (16) and
declaration (6) refusals. No original multi-file refusal reached a load.

| Stage | Frozen | Admission alone | Integrated |
| --- | ---: | ---: | ---: |
| Loaded with starts | 9 | 25 | 50 |
| Extraction admitted | 4 | 7 | 8 |
| Proved state safety | 4 | 7 | 7 |
| Unsupported | 290 | 287 | 286 |
| Induction unresolved before replay | 0 | 0 | 1 |
| Independently replayed violations | 0 | 0 | 1 |
| Still unresolved after replay | 0 | 0 | 0 |
| Resource-limited | 0 | 0 | 0 |

The 286 unsupported identities split into 119 frontend refusals, 125
source load gaps and 42 extraction refusals. A schema gap accounts for
37 of the 42. Four have a next-state match and one uses a local binding
in a choice arm. The finite-map schema also refused all 42.
[Scan.lean](Scan.lean) diagnoses these only after both extractors fail.

Only lost_unit failed induction. Its two arithmetic subgoals did not
close. The independent [kernel replay](Replay.lean) checks the original
stock export, the successful integrated read and the trace from (2,0)
through (1,1) to (1,0). The first invariant fails at slot 0. The report
checks byte equality of the two input files and requires an audited replay
before changing the final outcome. The induction column preserves the
failed attempt. No reachable-state enumeration is used.

## Reproduction

Use this directory's `just cold OUT LANE LEAN DUMP` with a fresh private
absolute output path under /private/tmp, the Lean guard, Lean 4.37.0 and
ast_dump. Alternatively use `just run OUT LANE LEAN DUMP` with an existing
map-induction build of the same base. This run reused the frozen 62-module
build from 0d7a6075e and rebuilt all frontend dependencies. The original
admission-only recipe still selects its own templates.

The raw induction table is models.tsv in OUT. The joined report is
integrated.tsv. Model*.log records tactic timing, Replay.log records
the independent witness and Audit.log checks standard axioms and both
legacy dependency closures. Timings are single observations.

## Final run

All 24 audited roots used only propext, Classical.choice and Quot.sound.
Both legacy dependency counts were zero for every root. The seven safety
proofs had 1126 imports each and the independent replay had 1114.

| Identity | Induction | ms | Excluded entries | Replay ms |
| --- | --- | ---: | --- | ---: |
| stock_ledger::conserved | proved | 3711 | inductive@6 | - |
| stock_ledger::lost_unit | unresolved | 7781 | inductive@6,expect@8 | 814 |
| asynch_interface::three_data | proved | 3721 | - | - |
| hour_clock::hc | proved | 2880 | - | - |
| hour_clock::hc2 | proved | 3078 | step_properties@2 | - |
| hour_clock::live | proved | 3327 | fairness@2,properties@3 | - |
| tcommit::three_rms | proved | 4306 | - | - |
| two_phase_handshake::mc | proved | 2912 | - | - |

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
| Extraction | tuple: field Stage / map: schema | 9 |
| Extraction | tuple: field Map / map: schema | 9 |
| Extraction | tuple: field Phase / map: schema | 5 |
| Extraction | tuple: next match / map: schema | 4 |
| Extraction | tuple: field Route / map: schema | 3 |
| Extraction | tuple: field Status / map: schema | 3 |
| Extraction | tuple: field Seq / map: schema | 2 |
| Extraction | tuple: field Set / map: schema | 2 |
| Extraction | tuple: field Bool / map: schema | 2 |
| Extraction | tuple: field Bit / map: schema | 1 |
| Extraction | tuple: choice arm with local / map: schema | 1 |
| Extraction | tuple: field Tee / map: schema | 1 |
