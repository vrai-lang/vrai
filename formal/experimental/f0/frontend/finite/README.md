# Bounded source safety replay

Run `just census OUT LEAN DUMP` here with a fresh absolute directory, stock
Lean 4.37 and the absolute path to `surface_ast_dump`. The build uses the
integrated frontend, source semantics and inventory walker. There is no tuple
extraction, SMT, model-specific Lean, installed selection or issuance.

The consumer is the experimental F0 proof search after integrated admission.
The [50 selections](../census/integrated/integrated.tsv) are all the loaded
and admitted rows of the frozen census. The runner checks all 166 source and
export hashes. It schedules priority examples first. Every job uses the same
search, replay and audit, in a fresh module directory.

## What crosses the boundary

1. The elaborator in `FiniteSearch` runs `Integrated.read` (the composed
   `Frontend.pipeline`) and [checked match elaboration](../semantics/README.md) before breadth-first
   `findTrace`. A semantic gap stops
   the attempt. A real diagnostic proposes a shortest trace, final state
   first. Otherwise `reach` proposes a deduplicated closure. The elaborator
   quotes the candidate as a literal and logs a readable copy. Search uses
   neither the expectation nor any property excluded by admission.
2. `Replay` proves `Job.verified` by kernel reduction and `Finite.sound`.
   Its conclusion records the linking, composition and admission equations,
   exact exclusions, and either `SemSystemV2.Safe` or `SemSystemV2.Violation` for
   that selection and literal. The V2 bridge requires the exact equality
   dispatch graph and the original SourceSem checker soundness lemmas. The latter proves the legal trace, clean prefix
   and exact first mandatory failure. Minimality is a search observation.
   The generic character-membership rewrite lets the kernel evaluate module
   name checks without reducing a classical iterator.
3. `Job.rejects` rejects a changed policy tag and rechecks a truncated closure or two independent corruptions
   of a counterexample (remove its start, alter its diagnostic). The audit
   compares the candidate log with the compiled witness and checks both
   theorem closures and import graphs. It requires the two checker soundness
   lemmas and pipeline in the result dependencies and rejects any reliance
   on the search definitions. Only standard axioms are allowed.

`full` means no exclusions. The proof then identifies the checked graph
with the canonical graph after linking and model composition. `projected`
includes even metadata-only exclusions. The excluded column retains names
and zero-based canonical entry indices. No temporal, fairness, step-property
or metadata claim follows from these results. Source safety includes
deadlock precisely when enabled in the selected frame. Export, input
custody, decoding, quotation and the Lean toolchain remain trusted.

## Reading the evidence

[match.tsv](match.tsv) includes every attempt. The runner compares old
verdicts against [the CP2 baseline](results.tsv). Only a successful kernel
replay, controls and inventory yield a verdict. Unsupported rows record the
first source gap found, with byte spans where available. Resource limits and
unexpected failures are separate. `states` counts proposed closure members
or trace states, including endpoints. Each case directory retains the input,
generated modules, logs and applicable inventories.

The 512 bound applies independently to each BFS queue traversal and to the
deduplicated closure size. Search, replay and audit have separate wall limits
of 15, 45 and 8 seconds per job. The replay cap increased from 30 seconds
and 4096 MiB after the voucher proof exhausted the original memory budget.
Lean runs serially with `-M8192` for replay, `-M4096` otherwise and
`-s65536`. Search and replay use 4M and 8M heartbeats per command.
The three process times include startup. The last two columns are Lean
theorem times within replay and should not be added to the process times.

## CP2 measurement on the 96e819429 integration base

The cold run took 109.96 seconds. Dashes in the checked-in table replace
empty fields. The 50 jobs yielded 10 safe closures, 3 checked violations,
36 unsupported and 1 over the state limit. No job failed unexpectedly.
Five safe results and two violations have no excluded entries. The other
five safe results and one violation apply to projected state safety.

All 13 verified roots used 8,203 constants and 1,117 imports each. The 13
control roots used 8,139 constants and 1,117 imports each. Both inventories
had zero legacy dependencies. Every root used exactly propext,
Classical.choice and Quot.sound. Controls rejected ten incomplete closures,
three truncated traces and three wrong predicate slots.

The largest remaining group is 18 selections whose first gap points at
a match expression, including lock. Five point at method calls, five at
random choices, four at set differences, two at closures, one at a bounded
table key and one at a binder type. The remaining two_phase_btm selection
exceeded the state cap. These are diagnostics from bounded search.

## CP4 measurement on the f2cd71973 finite base

The cold run took 180.51 seconds and peaked at 5,045,026,816 bytes RSS.
All 13 earlier verdicts retained the same witnesses apart from the new
policy tag. Of 18 previous match gaps, 17 yielded safe closures (two full,
15 projected). The remaining lock.two_procs selection reached an unsupported
bounded table key at bytes 354..367. The 64-state voucher closure used
14.021 seconds for replay.

| Scope | Safe | Violation | Unsupported | State limit | Failed |
| --- | ---: | ---: | ---: | ---: | ---: |
| Full | 7 | 2 | 3 | 0 | 0 |
| Projected | 20 | 1 | 16 | 1 | 0 |

All 30 verified roots used 8,278 constants and 1,119 imports each.
The 30 control roots used 8,209 constants and 1,119 imports each.
These and 25 shared roots passed the legacy and search checks. The only
axioms were propext, Classical.choice and Quot.sound. Replay rejected 30
changed policies, 27 incomplete closures, three truncated traces and three
wrong predicate slots. The shared roots include 13 semantic controls.

## Wave 4 Phase A

Use `just phase-a OUT LEAN DUMP` in this directory with a fresh absolute
output directory. The separate `just census` regression checks the 50
original loads against the 30 verdicts in [match.tsv](match.tsv).
Both reuse the same 166 source and export pins. The state, time, memory
and heartbeat limits above are unchanged. A separate start test gets the
replay wall limit with 4096 MiB and its audit gets the audit wall limit.

[Phase A](phase-a.tsv) selects every Wave 3 row whose first gap was
match admission (7) or a bounded table key (8, including increment_abstract).
The table records context checks only. The [semantics](../semantics/README.md)
describe the additional supported cases. On each row, `Start.ready` checks
successful selection, a passing or absent generated predicate and a
nonempty fault-free first step from every start. It also rejects an empty
closure and an altered policy. This test alone gives no safety verdict.

The search uses the expanded diagnosis and frozen successors. Each
successful job independently checks closure or trace and policy in Lean.
An empty or truncated closure, changed policy, truncated trace and wrong
failure slot are tested as applicable. Witnesses carry excluded setting
positions and one position per pending refinement. The full targets and
mappings remain in the plan computed from the graph. Neither expectations
nor the baseline outcomes select a verdict. A projected result leaves
all recorded exclusions open, including the step property in both
history_ghost_map cases. No refinement, fairness or temporal claim follows.

The new results are experimental and intended for the canonical frontend
consumer. There is no driver activation, contract change or issuance.

### Phase A results at the Wave 3 base

All 15 initial-step tests passed. Seven context closures passed replay
(two full and five projected). Seven reached later gaps. These were range
membership in barriers, a method on a linked receiver in lock_hs,
is_empty in simple_regular and set union over payload constructors in all
four voucher transactions. The remaining simple selection exceeded the
512-state limit. No target produced a checked violation. In particular,
the stale history model's step-property expectation is outside this check.

Each of the 15 start roots used 5,539 constants and 1,126 imports.
Each of the seven verified roots used 5,585 constants and 1,127 imports.
Each rejection root used 5,541 constants and 1,127 imports. The shared
audit also covers expanded soundness, conditional diagnosis compatibility
and 18 semantic controls. All roots exclude legacy translation and search
dependencies and use only propext, Classical.choice and Quot.sound.

## Canonical replay

Run `just canonical OUT LEAN DUMP` here. The [ledger](canonical.tsv)
preserves the 84 loaded identities, indices, exclusions and pending
requests in the [unified census](../census/unified/README.md). Fresh
source exports must match the pinned source and graph hashes.

[BoundSearch](BoundSearch.lean) proposes a breadth-first closure or a
trace in reverse execution order. [BoundData](BoundData.lean) encodes
typed literal values for replay. The separate Replay process reads
the original graph and the candidate JSON. It imports no proposal
module. The graph, model and coverage determine the context, including
the diagnostic for bounded keys. There is a single finite policy.
[BoundCheck](BoundCheck.lean) checks exclusions and uses
`F0.Canonical.finiteSafe` or `F0.Canonical.finiteViolation`. The conclusion
is a graph-bound canonical theorem. A gap never establishes a verdict.

Each successful job checks witness size and rejects changed coverage,
a missing pending request when present, a changed policy and an
incomplete closure or a broken trace and changed diagnostic. Audits
compare the witness with its saved encoding, check the proof dependencies
and reject search constants, proposal imports, alternate readers,
legacy translation dependencies and nonstandard axioms. Each of the two
match refusals has a separate kernel proof. Resource limits remain
512 states and 15/45/8 seconds for search, replay and audit respectively.
