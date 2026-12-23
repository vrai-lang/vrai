# Admission-only census, CP2

Base `0d7a6075e46e363b41575ab05a563f479bc1e8ef`. All 166 files, export
digests and 294 ordered identities match the [frozen census](../../census/).
No module or model normalization runs here. [models.tsv](models.tsv) records
each first failure, excluded key and canonical index, proof job and time.

| Cumulative stage | Frozen | Admission alone |
| --- | ---: | ---: |
| Successful source load including initialization | 9 | 25 |
| Tuple or finite-map extraction | 4 | 7 |
| Kernel proof | 4 | 7 |
| Unsupported | 290 | 287 |
| Unresolved | 0 | 0 |
| Resource-limited | 0 | 0 |
| Independently replayed violation | 0 | 0 |

Of 294 identities, 164 fail projection and 130 pass. Of those 130, 105
encounter a loader gap, 18 load but fail extraction and seven prove.
The first two categories together account for 269 remaining loading
failures. The baseline had 285. No search or counterexample replay runs.

Of the 101 original model-entry refusals, 70 pass projection. The other
31 comprise 20 constraints, six terminal settings and five unsupported
fairness forms (nested choices, range or expression binders and closures).
Of the 70, 54 encounter a later loader gap, including 21 declaration
defaults and 12 range bounds. Sixteen load, 13 stop at extraction and
three prove. The other 193 identities retain their loading outcomes.

| Identity | Excluded from state safety | Kernel ms |
| --- | --- | ---: |
| stock_ledger::conserved | inductive hints | 3583 |
| asynch_interface::three_data | none | 3614 |
| hour_clock::hc | none | 2545 |
| hour_clock::hc2 | step_properties | 2752 |
| hour_clock::live | fairness, properties | 2523 |
| tcommit::three_rms | none | 3184 |
| two_phase_handshake::mc | none | 2775 |

The three new results are [safety projections](../admission/README.md).
The four existing statements follow by empty-exclusion compatibility.
No handwritten strengthening is supplied. All seven proofs use the same
template. The clock results say nothing about the excluded requests.

## Reproduce

From this directory use `just cold OUT LANE LEAN DUMP` for a fresh build
or `just admission OUT LANE LEAN DUMP` with a completed map-induction
build at this base. Supply absolute paths, a private output directory
under /private/tmp, the fleet Lean guard, Lean 4.37.0 and ast_dump.
This run reused the 62-module build from the approved base archive.

The scan selects jobs only. Each Model*.lean quotes the original export,
checks admission in the kernel, then runs prove_tuple. Audit.log records
21 standard-axiom checks and zero legacy dependencies in both constant
and import closures. Each proof has 1120 imports. The six infrastructure
and control source modules include the existing external inventory helper.
