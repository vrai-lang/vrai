# Experimental F0 source induction (#557)

Phase 2 extends the proof-only experiment at `524bd596d`. The intended
consumer is a future experimental certification driver. This directory
changes no installed behavior, receipt or reviewed statement.

## Inputs and proof boundary

* F0Pilot uses the inline and helper graphs from `139a40278`. Each has a
  single Int field, literal start, equality guard and one write per arm.
  The weak graphs request only the lower and upper bounds. Both accept
  the same separate induction candidate, the interval [0, 2] excluding 1.
* F0Corpus imports the unchanged [Surface case 0081](../../../tools/surface/cases/case0081.spock)
  through ast_dump and SemQuote. Model `first` has a range field, a single
  write `(self.x + 1) % 3` and a requested upper bound. Its generated
  range slot precedes the request. Both deadlock policies work because
  the proof requires a nonempty fault-free singleton step. The theorem
  concerns the decoded graph. Parser correctness, ordinary checker
  acceptance and model `second` are outside the proof.
* F0Fragment keeps the ordered physical slots separate from the candidate.
  Without auxiliary input the slots themselves form the candidate.
  With `prove_scalar_with (some candidate)` the caller supplies a complete
  conjunction as typed List Test data. This does not edit the graph or
  add a request. The source reader still rejects the `inductive` key.
* F0Discharge checks the actual initial list, open step equation, storage
  and ordered predicate equations by definitional equality. A successful
  read alone cannot establish correspondence. F0Obligations requires
  initialization, definedness, preservation on defined outputs and
  implication to all physical slots. The tactic splits conditional writes
  and uses omega over arbitrary integers. For remainder, it checks the
  intermediate sum as well as the result, requires a positive modulus and
  proves the dividend nonnegative before using Euclidean mod. A negative
  dividend outside this fragment can leave an obligation unresolved.
* F0Induction is unchanged. No model-specific induction premises, reachable
  state search or hand-supplied state list enter the five positive proofs.

## Controls

F0Controls refutes preservation without strengthening at 1 to 3 (physical
slot 1). The stronger graph's arithmetic obligations transfer to the weak
graph's dynamics, proving 1 unreachable. Replay rejects the alleged trace.
Overflow instead fails definedness at 2 with all predicates holding and
preservation on defined outputs intact. Replay verifies the step fault
along 0 to 2. Both controls run on both encodings.

The candidate `tooWide` admits -2. It passes all three closure obligations
but fails implication to the requested lower bound. An invalid initial 1,
unsupported subtraction and a separate inductive entry test initialization,
extraction and source loading. F0Corpus also checks that -1 fails the
generated range slot alone and MAX faults before remainder. These are
observations at supplied rows, without any reachability assumption.

## Reproduction

Run this directory's `probe out lane lean dump` recipe with a fresh absolute
directory under /private/tmp and absolute paths to delivery-v2 lane_lean.py,
stock Lean 4.37.0 and the spock_types ast_dump example. It exports the graph
from the repository root, then builds serially with one worker. SemCheck
is imported only by the trace controls. F0Audit fails on any dependency
outside propext, Classical.choice and Quot.sound for the audited roots.

## Shared `.olean` cache and guarded build helper

`cache_build.py` (invoked through this directory's `justfile`) eliminates repeated
cold builds of shared F0 Lean layers across worktrees without weakening integrity:

* `just cache-layers` lists the shared module layers (`base`, `f0-core`, `frontend`,
  `canonical`, `finite`, `induction`, `v11`, `v11-cert`, `v11-sym`,
  `cli`). `cache-test` fails if a layer,
  or the CLI's own module list, lacks a module that one of its members imports.
* `just cache-build <out> [layer] [workers] [--extra Mod=Path ...]` stages a fresh
  output directory, reuses cached `.olean` files keyed by
  `(toolchain digest, flags, module, source_sha256, input files, transitive dep keys)` from
  `$VRAI_F0_OLEAN_CACHE` (default `~/.cache/vrai-f0-olean`), builds uncached modules
  in parallel topological order, and writes `SHA256SUMS` + `seal.json`.
  The toolchain digest covers the launcher, its shared libraries and every module of the toolchain,
  because `bin/lean` alone does not change when the kernel does.
* `--trust lane|merge|fresh|off` says which entries may be read. Lean does not check an imported
  `.olean` again, so an entry is worth what its writer is worth. The default, `lane`, takes any that is
  intact and is no evidence for a merge. [The receipts](frontend/v11_sym/README.md#receipts) explain the others.
* `just cache-build-guarded <out> <lane_lean.py> [layer] [workers]` runs every
  cache-miss Lean compilation through `lane_lean.py` while still reusing and
  populating verified `.olean` entries.
* `just cache-verify <out>` verifies `SHA256SUMS`, `seal.json`, exact file sets,
  and symlink absence fail-closed.
* `just cache-audit <out/lib> <Module> <Theorem> [--expect ...] [--ban ...] [--ban-import ...]`
  runs a fail-closed `B0V1Inventory.requireClean`, axiom, and dependency check.
* `just cache-test` runs unit tests, cold-vs-warm reuse, partial invalidation,
  and fail-closed tamper/audit negative controls.

## Phase 2 local measurement

The unchanged case0081.spock and exported JSON had SHA-256 digests
`3dbc4031907ea4e4a614e8fe655188b6ed09e9b50eb87f0103a306136e839ab3` and
`28259eba064d22b9f2e67266f0ccfdf24552a7ad4a2a1c10a9c1fcfda8970728`.
All 20 modules passed at pressure level 1. Each of 15 audited roots used
only the three allowed axioms. Four deliberate tactic failures in scratch
reported preservation (weak), definedness (overflow), initialization
(bad start) and implication (tooWide), respectively.

| One cold run | Phase 1 | Phase 2 |
|---|---:|---:|
| Positive proofs | 2 | 5 |
| Summed Lean guard wall, excluding AST export | 14.827 s | 17.928 s |
| Maximum process peak | 488.6 MiB | 508.6 MiB |
| Inline and helper commands | 592 / 640 ms | 437 / 357 ms |
| Strengthened inline and helper commands | | 324 / 356 ms |
| Corpus proof command | | 298 ms |

The workloads differ. Phase 2 includes JSON decoding, quotation and new
controls. The corpus module alone took 0.614 s including its controls.
These measurements do not establish scaling or a speedup.

## Phase 1 measurements at 524bd596d

For comparison the four positive F0 modules at `139a40278` were separately
rebuilt with the same flags and identical shared dependency artifacts.
The positive rows exclude shared dependencies, controls and audit. Root
measurements exclude imports. Command times include elaboration.

| Measurement | Handwritten | Generated |
|---|---:|---:|
| F0 positive modules | 4 | 7 |
| Summed positive guard wall | 1.416 s | 3.130 s |
| Positive root wall | 0.713 s | 1.514 s |
| Positive root peak | 280.1 MiB | 468.2 MiB |
| Positive root profiler type checking | 346 ms | 218 ms |
| Inline command | 253 ms | 592 ms |
| Helper command | 236 ms | 640 ms |

These are single-run observations on two encodings of one model. Phase 1
removes handwritten scalar proof cases at higher total cost on this fixture.
It does not measure scaling or establish coverage on independent models.
