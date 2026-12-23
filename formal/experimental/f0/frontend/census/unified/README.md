# Unified source safety census

[The census](unified.tsv) covers 294 ordered identities in 166 unchanged
files. The expanded loader initializes 84 models. The canonical union
contains 27 safety proofs and three checked violations. The induction and
finite engines agree on all 23 shared safety results. The supplied ledger
trace and the finite search independently establish the same violation.

| Evidence | Full | Projected | Total |
| --- | ---: | ---: | ---: |
| Canonical induction | 5 | 18 | 23 |
| Of which promoted scalar dispatch | 1 | 15 | 16 |
| Finite closure | 7 | 20 | 27 |
| Finite refutation | 2 | 1 | 3 |
| Overlapping safety proofs | 5 | 18 | 23 |
| Overlapping replays | 0 | 1 | 1 |
| Distinct canonical verdicts | 9 | 21 | 30 |

Relative to ff7244b94, loads rose from 50 to 84 and canonical safety proofs
from 10 to 27. The 16 previously elaborated induction proofs now have
canonical V2 statements. Finite closure additionally proves
`voucher_life_cycle::three_vouchers`. The other finite-only successes are
`ab_correctness::two_data`, `lost_update::one_proc` and `pcr_clean::five`.
The counterexamples are `die_hard::die_hard`, `lost_update::two_procs`
and `stock_ledger::lost_unit`. Induction remains unresolved on the last one.

## What counts

[Promotion](../integrated/Promote.lean) requires the exact graph equation
between the dispatch extractor and `SemSystemV2.lower`. Each successful
[theorem](../integrated/Attempt.lean.in) binds the integrated read of the
quoted original export and proves `SemSystemV2.Safe` on that admission
graph. The audit requires `SemSystemV2.safe_iff` in every proof closure.
Direct tuple and map proofs discharge the identity lowering equation.
The independent trace uses `SemSystemV2.violation_iff`. Finite jobs use
the [V2 checker](../../finite/FiniteCheck.lean) with its own replay,
corruption controls and dependency audit. The 16 dispatch proofs took
916–1646 ms each. There are zero elaboration-only verdicts.

`full` means state safety or a mandatory failure on the canonical selection
after linking and composition, without exclusions. `projected` includes
metadata-only exclusions. The table records canonical positions, pending
refinement targets and mappings. All 25 refinement requests on 22 models
remain pending, including ten requests on nine loaded models. Among the
84 loads, 32 exclude temporal requests, 18 exclude fairness and 15 exclude
step properties. None of those requests receives a verdict. The expectation
annotation never supplies evidence.

Only `distinct_canonical_outcome` contributes to the union. A dash means no
evidence in that column. The join rejects identity, scope, exclusion and
coverage drift. A safety proof conflicting with a checked violation raises
an error before publication. The 23 dual proofs and one dual replay each
count once. Seven accounting controls include conflicting evidence in both
directions, an unpromoted dispatch label and an unbound context verdict.

## Where the engines stop

The scan records 93 frontend refusals, 117 load gaps and 84 nonempty loads.
It checks ordered start equality for the previous 50. Induction admits
24 and refuses 60. Finite attempts yield 27 closures, three violations,
48 unsupported canonical results and six resource limits.

[Expanded extraction](Expanded.lean) checks tuple and map plans on the
loaded contexts and checks dispatch against the admission graph. All 34
new loads refuse induction. Their `graph_load` diagnostics explain why the
same 34 cannot currently yield canonical V2 graph proofs. Seven fail match
admission. For the other 27 the frozen graph loader rejects record types
(11), range bounds (11) or model entries (5). A successful initialization
alone cannot establish a graph-level result.

[Additional finite checks](LoadedFinite.lean) take the expanded starts
and context only where the V2 methods are unchanged. They refuse rejected
matches and use the source search, closure and trace operations. One
kernel-checked 83-state closure for `pcr_stages::five` appears only in
`context_only`. Its refinement remains pending. The context proof and
truncated-closure control are audited separately. It contributes zero
canonical results. The other new loads give 28 unsupported attempts and
five resource limits. Two ddmin models hit recursion depth, one hit the
state limit, and pcr_product and real_time_hour_clock exhausted the 45 s
context budget. The prior two_phase_btm case hit the state limit.

## Reproduction and evidence

Use `just cold OUT LANE LEAN DUMP` here with a fresh absolute output root,
the serial Lean guard, Lean 4.37.0 and the surface AST exporter. To reuse a
frozen map-induction build, run the [integrated recipe](../integrated/)
in `OUT/induction` first, then `just finish OUT LANE LEAN DUMP`. The measured
run reused the compiled integrated dependencies from ff7244b94 and ran the
changed modules, scan, proofs, independently built finite engine, controls
and audits directly. There is no driver activation or certificate issuance.

The source and export hashes and ordered identities are pinned. The final
table is `OUT/unified.tsv`. Lean theorem times are in milliseconds. Finite
search, replay and audit columns measure process times. Proof and control
times are included in replay. Case numbers are zero-based corpus positions.
The prior jobs use `finite/caseNN` under OUT with a 512 bound and 15/45/8 s
search/replay/audit limits. New jobs use `expanded/caseNN` with the same
bound, a combined 45 s context budget and 8 s audit budget. Their combined
time is `context_ms`. Timings are single observations.

All 173 audited roots used only propext, Classical.choice and Quot.sound
with zero legacy constants and zero legacy imports.

| Audit under OUT | Roots |
| --- | ---: |
| `induction/Audit.log` | 50 |
| `modules/src/KernelAudit.log` | 28 |
| `induction/LoadingAudit.log` | 8 |
| `finite/MatchAudit.log` | 25 |
| `finite/case*/Audit.log` | 60 |
| `expanded/case220/ContextAudit.log` | 2 |
