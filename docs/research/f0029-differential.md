# F0029 production differential

[F0029](../F0029-evidence-producing-elaboration.md#m4b-pilot) replaces the production checker
only after its verdicts are shown compatible with today's on supported inputs. Its
"How to establish verdict compatibility" steps require running both frontends on identical
exported inputs, including directed generators for the new rules, comparing per request, and
minimizing every difference into a regression. An earlier assessment found that neither fuzz
suite reached the supported proof fragment: `ci/fuzz/gen.py` writes match-heavy programs over
one `State` record, which the finite driver refuses. This harness closes that gap.

## What runs

[`ci/differential`](../../ci/differential) compares three checkers on each input.

| Checker | Invocation | What it reports |
| --- | --- | --- |
| Rust engine | `spock check --json --no-cache --ignore-expect --workers 1 --max-distinct 20000` | outcome kind, violated invariant, trace values, distinct, generated, depth |
| Production Lean | [`ProductionVerdict.lean`](../../formal/experimental/differential/ProductionVerdict.lean), evaluating `pipeline verdict`'s `verdictLine` over `Tr.accept` in one stock-Lean batch | safe or unsafe, empty init, rejection reason, and for safe distinct, generated, depth |
| F0029 driver | `spock check --experimental-certify` from an `experimental-driver-install` | certified safe or violation (kind, invariant, trace), unsupported, inconclusive, evidence failure |

The installed driver already carries the production checker and translator up to
`Pipeline.Surface.Tr.Model`. [`production_modules.py`](../../ci/differential/production_modules.py)
copies its modules and compiles the remaining 67 production leaves (through
`Pipeline.Surface.Cli`) with the guarded runner, one leaf at a time. No production source
changes. The template's front end is `Tr.Frontend.tr`'s `meaning` field verbatim;
`verdictLine` reads nothing else. The compiled `pipeline` executable is not used because
lake cannot run under the guarded runner.

Every driver output passes `driver_report.report_for`, the installation's own contract check.
A contract failure is a `protocol` cell.

## Inputs

* **Corpus.** Every variant `coverage_cases.py` writes for `driver_cases.py`, every model of
  `formal/experimental/f0029/fixtures`, and five specs the driver tests certify
  (`lost_update` both models, `channel`, `hanoi`, `fifo`).
* **Regressions.** [`ci/differential/regressions`](../../ci/differential/regressions), the
  minimized programs of earlier disagreements, every model.
* **Directed generation.** [`directed.py`](../../ci/differential/directed.py), one program
  per seed, deterministic. It combines an atom carrier bound by the model, actor choices with
  bound multi-arm calls, helper actions holding the choice, generic helpers on writes and
  predicates, checked Int and Nat arithmetic (Nat debits that can fault, Int at 2^63 that
  overflows, mixed Int/Nat predicates), range types and range binders (inclusive and
  exclusive), maps keyed by atoms or ranges with comprehensions and update chains, sets with
  union, difference and membership, enums, initial choices (set binders and `any` arms),
  spread, `Self` and full record literals in shuffled field order, `if`/`else`, quantified
  invariants, state constraints and both deadlock policies. State spaces stay far below the
  driver's 1,024-state cap. Missing guards, debits and tight invariants produce violations,
  range violations, faults and deadlocks on purpose.

## Comparison

Each input yields three pairwise cells: `rust~f0029`, `rust~production`, `production~f0029`.
See [`compare.py`](../../ci/differential/compare.py).

* **agree.** Both decided and every compared field is equal. Fields: the verdict; the failure
  kind (violation, range, fault, deadlock), except against production, which reports only
  unsafe; the violated invariant; the counterexample length; distinct states of a complete
  safe search (and generated and depth for Rust against production, as in
  `ci/elabdiff.py verdicts`).
* **disagree:FIELD.** The first differing field.
* **notes, not failures.** Two shortest counterexamples visiting different states. Traces whose
  value encodings this harness does not relate (enums, sets and sequences). Trace values are
  compared through a canonical flattening of records, maps, atoms, integers and Booleans.
* **refused, both_rejected.** Counted, never agreement.
* **accepts_rejected, protocol.** Fail the run like a disagreement.

An always-refusing F0029 fails the run through floors on certified safe and certified
violating cells that agree with Rust, and a floor on the number of constructs reached. Each
run also plants seeded changes into agreeing outcomes (verdict, distinct, property, trace
length) and fails if any planted change is classified as agreement.

## Minimization

`--shrink` minimizes each new disagreement against only the two disagreeing checkers, with a
predicate-parametric loop in [`shrink.py`](../../ci/differential/shrink.py): impl members and
items, then lines, then choice arms, list entries and `ci/fuzz`'s expression candidates. The
budget counts checker calls (default 40). The result lands in `WORK/disagreements/KEY/`.
Commit it under `ci/differential/regressions/` with a `known.txt` line only after review.

## Coverage accounting

[`coverage.py`](../../ci/differential/coverage.py) reads 44 constructs off the exporter's
source graph of each case. A construct is reached by a case only when F0029 decided there and
was compared with Rust. The table prints presence and reach for every construct, split into
generated and corpus, and marks zero reach. `just static SEEDS DUMP` prints what the generator
writes without running a checker.

## Recipes

From `ci/differential` (`just --list`). Runs need the host's guarded `lane_lean.py`.

```
just install /Users/vera/github/vrai/.codex-fleet/delivery-v2 /private/tmp/NEW   # from clean
just pr /private/tmp/NEW/driver /private/tmp/NEW/production /private/tmp/NEW-pr
just nightly /private/tmp/NEW/driver /private/tmp/NEW/production /private/tmp/NEW-nightly
just test
```

## Proposed CI wiring

Not applied: the coordinator gates workflow changes. The driver's runner must be the host's
`lane_lean.py`, so a hosted runner cannot run `pr` as written.

1. Hosted `Gate`: add `just -f ci/differential/justfile test` (tool-free, under a second).
2. Host job per PR touching `formal/experimental/f0029`, `formal/Pipeline`, `formal/Surface`
   or `spock/crates`: `just install` once per revision (cache the directory by revision),
   then `just pr`. Fail on its exit code. Upload `summary.json` and `cells.jsonl`.
3. Nightly host job: `just nightly` on `main`, open an issue for each new minimized case.

## Results

See the lane log for the runs at each checkpoint. Numbers below are filled from the latest
committed run.
