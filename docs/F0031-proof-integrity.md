# F0031. What the prebuilt checker must establish before Spock reports a result

Status: Draft for discussion

Build one experimental checker. At release, use Lean's kernel to check the general proofs about its decisions. At run time, the compiled program checks evidence for the requested model. Only its checked result may reach the user or count. Ordinary Spock supplies comparisons in release tests. There is no per-answer theorem, kernel invocation, replay sample or archive.

**What varies | What is proved | Who supplies the invariant**

Runs and submitted evidence vary within the requested model | acceptance entails its stated claim or a checked violation at the reported scope | the author supplies the properties, filters and any invariant. Parameters, population, topology, data and message shapes stay fixed. A theorem over all sizes needs its own quantified statement.

## What an answer means

“Spock used a prebuilt checker for this fixed-model scope and generated no kernel proof to replay. This result relies on faithful source translation and decoding, accurate delivery, and the checker’s compiler, linker and runtime.”

Show this qualification with the build, experimental and unsigned markers, scope, verdict and any witness. A refusal gives a reason and makes no assertion about the model. Never call a particular answer kernel-checked.

Start with plain and filtered finite safety. For example, a filtered proof can depend on which transitions were admitted. An accepted filtered answer must name the filters, methods and positions in source order. Substituting the plain scope invalidates it even if both answers happen to agree.

[checkBytes_sound](../formal/experimental/f0/frontend/compiled/source/CheckBytes.lean#L576-L595) assumes `FaithfulExport`. For plain acceptance there is a source meaning, the reply is correct for every such meaning, and another accepted submission cannot establish the opposite outcome. Filtered safety requires its own scoped theorem and the same exclusion. Each later route must prove every outcome it can return. A two-sided route must exclude opposite answers. A holds-only route such as `StepBehavior.check_sound` proves just its scoped holding result. A proposed violation there must be refused. Exactly one route owns a request, even when it refuses. Neither search completeness nor a verdict for every input follows.

## One release, three checks

### [#2049](https://github.com/vrai-lang/vrai/issues/2049) · Which code and statement?

A reviewer selects a trusted auditor, toolchain, baseline and inventory outside the candidate. Record routes, exact theorem names, modules, permitted imports, axioms, executable entries and writers. Disable Git replacements (`GIT_NO_REPLACE_OBJECTS=1`), verify a clean tree at the pinned revision and elaborate it in isolation with pinned dependencies, no inherited objects or writable shared cache. Check regular staged objects in a fresh, network-disabled environment without candidate plugins or shadow paths.

Compare elaborated statements, definitions, reduction rules and imports. Explain the first differing dependency path. Omit proof bodies only from statement identity. Report source drift separately. Leave [F0024](F0024-agent-loop.md#experimental-lean-statement-freeze) and [human sign-off](../REVIEW.md) intact.

Run pinned `leanchecker --fresh` per target module, then require all named roots, targeted replay and proof dependency audits. Fresh replay alone admits axioms and skips unsafe and partial declarations. The proved closure includes the named proofs and every definition the checked functions depend on. Reject project opaque implementations, unsafe or partial code and undeclared axioms there. Outside it, list trusted support such as JSON decoding and native dispatch by symbol, source, digest and call direction. No checked function may reach that support. Reject disallowed imports. Permit only `propext`, `Quot.sound` and `Classical.choice` in proofs. Reject project axioms and unapproved compiler extensions even outside the roots.

**The clean build is the only checker build.** A local substitution can disappear during inlining. A fresh checkout still applies it. After kernel replay, load the audited terms into a fresh environment with pinned libraries and only independently approved metadata, primitives and rules. Generate the checked functions and their transitive code there. Compile a recursive term directly, or use the right side of its kernel-checked unfolding equation or of an explicitly listed, unconditional equality for that exact definition that the kernel has checked. A compiler attribute alone has no effect. Stop if none works. Link only these outputs and inventoried support. Never fall back to ordinary project objects. Emission through final linking remains experimental. Accept an inlined identity replacement. Reject forbidden dependencies and unapproved passes. A planted wrong result must be excluded or stop release. Build no ordinary native checker. No substitution log is required. Record the revision, tree, tool versions, options, generated C, native objects, link inputs, runtime dependencies and installed files. Hash the final native checker and embed its digest in the Rust command at build time. An independently authenticated release manifest pins both files. The installer verifies both. The command verifies the immutable executable it actually starts against the embedded digest. Accept no caller pin. On mismatch report `checker identity mismatch` on stderr as a transport failure, with no verdict, count or fallback. Missing provenance leaves that target incomplete. This identifies the build without proving that compilation preserves meaning.

### [#2050](https://github.com/vrai-lang/vrai/issues/2050) · Which request?

Freeze the entry and ordered import paths and bytes once. Resolve settings and export the graph from that snapshot. Bind model, version, options, limits and request identity. Compare the framed graph and every path and byte with the frozen snapshot, even when a replacement has a consistent new digest. Select one route from the resolved source before search. Check the proposed evidence against that request in the same call. A different proposal may be valid, but only the accepted result of this call can be delivered.

Reject substitutions, ambiguous encodings, extra frames, mismatched duties, failure locations, traces and exits. A fault, unsupported combination, failed proposal or exhausted budget cannot trigger a second route. Do not retain user sources for later replay.

### [#2051](https://github.com/vrai-lang/vrai/issues/2051) · Which output?

Only the validator can construct a private verdict after the process has finished and limits and cleanup have succeeded. Derive text, JSON, exit and counting records from that value. Test reordered dispatch. Structural results cannot establish proof replay. Check all writers and exits against the inventory using the pinned build's Rust MIR and the native dispatch paths. An unresolved path remains uncovered. Exercise the installed command without Python, Lean tools or a checkout.

### Exit contract

| Interface | Exit | Meaning |
|---|---:|---|
| Compiled checker and installed path | 0 / 1 | Checked safety / checked violation, only with the corresponding validated reply |
| Compiled checker and installed path | 15 | A valid refusal, including unsupported or exhausted, with a reason |
| Installed command | 150 | Invalid source or specification, no verdict |
| Installed command | 70 | Transport, timeout, setup, identity or finalization failure, diagnostic only, no valid reply |
| Command invocation | 2 | Usage error, no verdict |
| Legacy certified run or fair past/deadline driver | 150 | Evidence failure under the old contract, never a compiled verdict |
| Legacy source certificate | 15 | Unverified under the source-certificate contract |
| Release audit | 0 / 1 / 2 | Selected checks passed / rejected / incomplete |

These are proposed installed semantics. A consumer needs both the exit and the typed result. Only a valid refusal, from the checker or from route selection before it starts, earns 15. A missing or malformed frame is a transport failure. Never promote a projection, grade, ordinary answer or fallback.

## Release tests and completion

Run affected comparisons on changes to readers, search, checking, tools, output or packaging, and the whole release set on every target before shipment. Compare both outcomes, small and large examples, imports, ordered duties and comparable failures with ordinary Spock. Check each witness legally, requiring identical paths only when specified. Use hand-derived graphs, import swaps and planted faults where parsing and resolution are shared. In the excluded-start fixture `hidden_start`, ordinary Spock reports `below_nine` at `x=9` (raw 12). The compiled checker refuses because the filter excludes that start. Assert both outcomes, record the comparison gap and give it no credit. A change on either side requires investigation.

Before enabling fair past, require [history_ok and history_bad](../ci/language_pairs/first/history.spock), the latter with prefix [0, 2], index 1 and a legal fair continuation. Ordinary search cannot establish that continuation. Check tiny graphs independently, including an unfair trap and an unrelated pair. For deadlines include the source claim and the exact trigger. An unexpected disagreement or missing required comparison blocks release. List expected refusals separately and award no credit.

The current [vrai audit](../spock/crates/vrai-audit) compares records and stages inputs. Extend its versioned JSON with release, `--structural` and `--self-test` reports. Include target, pins, digests, roots, omissions, stage and first failure. A `just proof-integrity` recipe delegates to it. Audit controls require 2 on missing pin or timeout, 1 on a mismatched pin and rejection of an unrelated corrupted safe theorem during fresh replay. Object comparison alone cannot attest a revision. No new required CI gate is introduced here.

## First count and issue closure

**First count, proposed for approval.** Only plain and filtered finite safety on one identified target qualify. Require clean emission, independent pins, real isolated replay of both roots, verified package identity, installed request binding and finalization, and passing release comparisons including negative controls. Reconcile both complete denominators on that package under the existing review, coverage and counting rules. Keep `full_constrained` and `full` separate. A wrong answer blocks counting even if the validator caught it. Until approved and demonstrated, label runs as measurements only.

Before counting without the full writer inventory, require the sibling privacy test to fail for the intended reason and independent inspection of all writes under `spock/crates/spock/src/compiled/` to find one verdict sink. Use a separately pinned test stub in a clean room to exercise every refusal, including unsupported and exhausted cases, plus timeout, invalid input, malformed reply, cleanup failure and wrong executable identity. Assert each exit and zero verdict records on every channel. The bad pin must fail before launch. No stub override ships.

For the proposed first count only, admit reviewed first-party code with independently pinned inputs and tools. Require a new VM lease from a verified base, an empty private build root and no shared cache. After setup deny network access and test that denial. Require user, mount, PID and network namespaces, read-only input binds, fresh process state and verified PID-1 teardown. Record missing per-phase `pids.max`, `memory.max`, `cpu.max` and `cgroup.kill` as omissions. A runaway phase can exhaust the whole job. Missing checks, timeout or uncertain cleanup leave the audit incomplete. No foreign input for replay under this exception.

This allows a count before an exhaustive writer inventory and a second independent reproduction. An extra output path or a package that only the original reviewer can reproduce might escape notice. Only a pass for the approved, limited audit profile qualifies. List all omissions with the result. Full audit status stays incomplete until every closure check passes.

**Issue closure.** Freeze the initial inventory to plain and filtered safety. Require the shared report and self-test, complete structural coverage of those routes, demonstrated full isolation including per-phase cgroups and a second reviewer’s reproduction of the applicable checks on the same installed build. Close #2049 for proof and build, #2050 for binding and comparison, #2051 for delivery and writers. A later route must add its own row, roots, allowed outcomes, controls and writer evidence before admission. Unknown or retired paths stay visible. Adding a route does not reopen this milestone.

## Trust, cost and migration

Trust human review, the auditor, clean emitter and its recursive unfolding-equation extractor, Lean's kernel and object reader, host and isolation, Git, pinned dependencies, parser, resolver, exporter, decoders, Lean and Rust compilers and runtimes, C compiler, linker, loader and delivery. The theorem does not prove these implement the intended translation or execute it faithfully. A bug missed by release tests could escape, and users lose independent replay of a particular result. The proposed offline `--request` audit and retained per-run proof package are withdrawn.

[Vane builds with Lake inside Nix](https://github.com/aurora-silicon/vane/blob/313d0b67e7ac5d3010c8ca093a60656fbb41d230/flake.nix#L250-L267), [replays proofs and tests the executable separately](https://github.com/aurora-silicon/vane/blob/313d0b67e7ac5d3010c8ca093a60656fbb41d230/flake.nix#L345-L556), and [requires a verified token for ELF output](https://github.com/aurora-silicon/vane/blob/313d0b67e7ac5d3010c8ca093a60656fbb41d230/Vane/Cli/Emit.lean#L211-L220). Vrai adds a clean emitter, Linux process isolation, Rust–Lean request binding and Rust writer inspection.

[Vane’s audit](https://github.com/aurora-silicon/vane/blob/313d0b67e7ac5d3010c8ca093a60656fbb41d230/Test/Audit.lean#L635-L666) rejects visible `implemented_by`, `extern` and saved `csimp` entries in the modules it audits. A local `csimp` can affect code without leaving a saved entry, so Vrai emits from replayed terms with pinned rules instead of relying on that check alone.

Record cold and warm latency, peak RSS, binary and evidence sizes for small and large cases. Separate build, audit and comparison costs.

Replace Python one capability at a time after comparing scope, witnesses, refusals, limits and callers. Keep the old route separate until parity or explicit retirement. Add no Python.

“Compiled-checker coverage counts only answers from one pinned build that passed the approved release audit (with any approved omissions stated), under one source-only policy, trusting source translation and decoding, delivery, and the Lean, C and Rust compilers, linker and runtime, with scope and outcome reported separately.”

Reconcile all 455 language pairs and all 294 corpus models as separate series, each in full on the same pinned build meeting the approved counting conditions. Record all refusals, errors, unsupported routes and omissions. Keep historical results under their old names. Follow [F0030](F0030-proof-direction.md) for scope, grades and separate discovery and family measures. No previous result transfers automatically.
