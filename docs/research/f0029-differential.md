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
* **witness_order.** Rust and F0029 both unsafe with a different first failure (kind or
  invariant). F0029's certified failure stands, and Rust's alternate witness is checked on its
  own: [`witness.py`](../../ci/differential/witness.py) guards the original step with
  `require` along the witness, stutters elsewhere and keeps only the violated invariant, and
  F0029 must certify that violation along a trace equal to Rust's. Counted, never a
  disagreement. An uncertified witness stays `disagree:failure` or `disagree:property`.
* **out_of_scope.** Rust reports a violated predicate listed only under `inductive` (spock
  checks those on every reachable state) and production, whose verdict lists `inductive` under
  `ignored`, reports safe. A predicate that `invariants` also lists stays in scope.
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

## Guards

Every Lean leaf, in the driver and in every build recipe, runs under a guard whose last stderr
line the driver checks (`exit`, `mode`, `stop_reason`, `wall`, `peak_bytes`). On the Mac host
it is `delivery-v2/lane_lean.py` around `lean_guard.py`; on Linux (GitHub-hosted CI) it is
[`ci/guard/linux_lean.py`](../../ci/guard/linux_lean.py). The driver accepts the Mac guard
only on macOS and the Linux guard only on Linux, and pins the guard's bytes (with
`lean_guard.py` on the Mac), so the guard's identity is part of the checker digest every
report carries.

| Limit | Mac (`lane_lean.py`, `lean_guard.py`) | Linux (`linux_lean.py`) |
| --- | --- | --- |
| Program | a stock elan Lean, `-j1`, no `--run` | the same checks |
| CPU | `RLIMIT_CPU` 900 s | `RLIMIT_CPU` 900 s |
| Wall | 1,080 s, then SIGKILL | 1,080 s, then SIGKILL |
| Files | `RLIMIT_FSIZE` 64 MiB, `RLIMIT_CORE` 0 | the same |
| Own memory | RSS from `ps` every 50 ms below 16 GiB; final `ru_maxrss` below 16 GiB | RSS of the process tree from `/proc` every 50 ms below 16 GiB; final `ru_maxrss` (KiB, converted to bytes) below 16 GiB |
| Shared memory | every Lean of the host below the slot pool, with room for a full 16 GiB slot at admission | every Lean of the user below the pool, with the same admission rule |
| Slots | 7 fcntl-locked lane slots, waiting up to 30 minutes | one slot per 16 GiB of physical memory, at least one, waiting up to 30 minutes |
| Pressure | `kern.memorystatus_vm_pressure_level` normal; swap growth below 256 MiB | PSI `full avg10` at most 10 where the kernel reports it; swap growth below 256 MiB |
| Network | seatbelt `deny network*` | a new user and network namespace; the guard fails closed without one |
| Child processes | seatbelt `deny process-fork` | not denied; counted in the sampled tree and killed with it |
| Writes | seatbelt: only `/private/tmp`, `/private/var/folders` | not confined; the hosted runner is a fresh single-tenant VM |
| Status | `mode: direct`, `peak_bytes` in bytes | the same object plus `guard: linux` |

The last two rows are confinement, not resource limits, and the Linux guard does not
reproduce them. States (at most 1,024 for finite search) and threads (`threads: 1`,
`memory_mib: 16384`) are request limits the driver checks before any leaf runs, on both
platforms. A 16 GB hosted runner gets one slot, so its leaves run one at a time.

## CI

[`differential.yml`](../../.github/workflows/differential.yml) runs on GitHub-hosted Linux and
is not yet required by Gate:

* `unit`, on every PR, merge group and main push: `just -f ci/differential/justfile test`.
* `corpus`, on PRs and merge groups whose diff touches F0029, scope, semantics, Pipeline,
  Surface, the crates or the harness: `install-linux` (cached by its inputs), the guard's
  tests against real Lean, then `just pr`.
* `semantics` and `scope-joint`: the #531 and #580 recipes, on trees that carry them.
* nightly: a clean `install-linux` without cache, the driver's own cases, then seeds 1:400
  in four shards with `--shrink`.

## Graduation edge

[`graduation/`](../../ci/differential/graduation) holds controls the first graduation must
refuse: set difference, intersection, a constant range endpoint and an arithmetic one. A run
lists every decided F0029 cell that uses one of those constructs under `GRADUATION`;
`--require-graduation` makes that fail. The installed driver at pins `3c456940eadb7899`
certifies all four controls.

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
