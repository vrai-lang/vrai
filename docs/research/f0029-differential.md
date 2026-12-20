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
| Production Lean | [`ProductionVerdict.lean`](../../formal/experimental/differential/ProductionVerdict.lean), evaluating `pipeline verdict`'s `verdictLine` over `Tr.accept`, one guarded stock-Lean process per case (default 120 s, over it the cell is refused) | safe or unsafe, empty init, rejection reason, and for safe distinct, generated, depth |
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
  minimized programs of earlier disagreements, every model. Each file's `// expect PAIR CLASS`
  header lines pin the class of its cells, and the run fails when one changes.
* **Directed generation.** [`directed.py`](../../ci/differential/directed.py), one program
  per seed, deterministic. It combines an atom carrier bound by the model, actor choices with
  bound multi-arm calls, helper actions holding the choice, generic helpers on writes and
  predicates, checked Int and Nat arithmetic (Nat debits that can fault, Int at 2^63 that
  overflows, mixed Int/Nat predicates), range types and range binders (inclusive and
  exclusive), maps keyed by atoms or ranges with comprehensions and update chains, sets with
  union, difference and membership, enums, initial choices (set binders and `any` arms),
  spread, `Self` and full record literals in shuffled field order, `if`/`else`, `let`,
  sequences, a plain function, quantified invariants, explicit `inductive` strengthening,
  state constraints (always the final model entry, the only position the driver reads), both
  deadlock policies and a second model at another carrier size. State spaces stay far below the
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
* **notes, not failures.** Two equal-length counterexamples visiting different states (either
  checker may pick any shortest path), and traces whose value encodings this harness does not
  relate (variants with payloads). Trace values are compared through a canonical flattening
  of records, maps, sets, sequences, atoms, payload-free variants, integers and Booleans.
* **refused, both_rejected.** Counted, never agreement.
* **out_of_scope.** Rust reports a violated `inductive` strengthening (spock checks those
  predicates on every reachable state) and production, whose verdict lists `inductive` under
  `ignored`, reports safe. Counted, never agreement.
* **accepts_rejected, protocol.** Fail the run like a disagreement.

An always-refusing F0029 fails the run through floors on certified safe and certified
violating cells that agree with Rust, and a floor on the number of constructs reached. Each
run also plants seeded changes into agreeing outcomes (verdict, distinct, property, trace
length) and fails if any planted change is classified as agreement.

## Minimization

`--shrink` minimizes each new disagreement against only the two disagreeing checkers, with a
predicate-parametric loop in [`shrink.py`](../../ci/differential/shrink.py): impl members and
items, then lines, then choice arms, list entries and `ci/fuzz`'s expression candidates. The
budget counts checker calls (default 40). A candidate is first checked to load and to keep
Rust's outcome, which costs milliseconds and is not charged. The result lands in
`WORK/disagreements/KEY/`.
Commit it under `ci/differential/regressions/` with a `known.txt` line only after review.

## Coverage accounting

[`coverage.py`](../../ci/differential/coverage.py) reads 48 constructs off the exporter's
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

Runs on the shared host with driver pins `3c456940eadb7899`. Seeds 1:320 give 397 generated
cases (a seed with a second model gives two).

| Run | Cases | rust~f0029 | rust~production | Counterexamples compared |
| --- | --- | --- | --- | --- |
| `pr` at 238a2dec1: corpus, regressions, seeds 1:40 | 99 (44 corpus, 4 regression, 51 generated) | 82 agree, 15 refused, 2 expected `disagree:failure` | 96 agree, 1 `out_of_scope`, 2 refused | 42, all equal state by state |
| seeds 41:160, reclassified at 41429ad0e | 152 generated | 112 agree, 38 refused, 2 `disagree:failure` | 145 agree, 3 `out_of_scope`, 4 refused | 75, all equal |
| corpus, regressions, seeds 161:320 at 41429ad0e | 244 (44 corpus, 6 regression, 194 generated) | 181 agree, 57 refused, 6 known or expected `disagree:failure` | 239 agree, 2 `out_of_scope`, 3 refused | 109, all equal |

The last run certified 72 safe and 109 violating cells in agreement with Rust, caught all 200
planted changes and reached 48 of 48 constructs. The PR run reached 47 (Int products appear
only in refused corpus cases there).

### Disagreements

1. **Which failure is reported** (`disagree:failure`, rust~f0029; seeds 122, 297, 312).
   When a program both violates an invariant and faults on a step, the two report different
   failures. Observed: at a state that both violates and faults, Rust reports the violation
   and F0029 the fault (equal one-state traces, seeds 122 and 297); across states, Rust
   reports the failure it meets first in expansion order, and F0029 reported the fault, whose
   trace was never longer than Rust's (in `layer-order`, a two-state fault against Rust's
   three-state violation). The F0029 ordering is inferred from these probes, not from its
   source. Verdicts agree, both answers are real failures of the program, and swapping
   choice arms makes the two agree.
   Regressions: `fault-before-invariant`, `first-failure-order` (and `-swapped`),
   `layer-order` (and `-swapped`).
2. **Explicit `inductive` strengthening** (`out_of_scope`, rust~production; seeds 97, 120,
   264). spock reports the reachable violation of an `inductive` predicate. Production's
   verdict lists `inductive` under `ignored` and reports safe. F0029 tries the strengthening
   and stops inconclusive with a counterexample to induction marked "reachability unknown"
   that is reachable. Regression: `inductive-scope`.

When Rust stops at the `inductive` violation, that case's `invariants` are not compared with
production. `known.txt` lists disagreements per seed, so a new seed in a known class still
fails a run; a class-level entry would fit this difference better.

No verdict disagreement between Rust and F0029, and no Rust and production verdict
disagreement inside production's scope, has been found.

### Refusals

F0029 refused 57 of 244 cells in the last run: `F0029.Machine.Stop.declarations` (most often
with a bare `self` arm in `next`'s choice, or with a plain function), induction inconclusive
on Int arithmetic, `sequence column`, `Stop.action "init"`, and the 1,024-state cap.
Production refuses only past its 120 s interpreted search.
