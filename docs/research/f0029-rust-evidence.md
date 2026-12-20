# Experimental F0029 Rust search evidence

The [installed certification gate](f0029-rust-capture.md) uses this
private handoff for Lost Update and transaction commit. The isolated
deadlock closure candidate adds two-phase handshake. The
[consumer](f0029-rust-consumer.md) proves the verdict for the quoted inputs.
The Rust parent binds those inputs to its retained execution.

## B3 to B1/B2 interface

The [JSON Schema](f0029-rust-evidence.schema.json) describes a private
handoff. Its root describes `rust-run.json`. The fragment `#/$defs/claim`
describes the success reply `claim.json`. Closures and named replays
retain `vrai.rust-search/1` and `vrai.rust-search-claim/1`. Only mandatory
deadlock replay uses `vrai.rust-search/2` and `vrai.rust-search-claim/2`.
Reject a version and kind mismatch in either direction. This is data only. The pinned installation
selects the consumer, proof roots and permitted dependencies. Neither
file names executable code, imports, paths to proofs or a strategy.

### Custody and comparison by B3

1. Before search, pin the CLI, exporter, verifier, proof inputs,
   build record and toolchain. Generate a fresh 32-byte nonce.
   Freeze the root-relative entry, model, concrete bindings, exact
   arguments, environment, settings, complete UTF-8 file bytes, edges,
   selected graph, ordered requests, mandatory checks and independently
   lowered program. Check each graph read against that snapshot.
2. Use the [certified-run execution rules](../certified-run.md#custody-and-execution).
   Capture one child under the experimental flag. Preserve its exact
   stdout, stderr, engine report and real process exit. Reject missing
   or ambiguous input, IR or result events, a cache hit, unchecked
   obligations and conflicting modes. Compare the public verdict,
   model, counters, predicate and rendered trace against the raw result.
3. Retain the independent parent record before handing off the packet.
   Compare the observed input and program to the original selection,
   settings, bindings and lowering. Preserve span and file tables.
   [Program](../../spock/crates/spock_ir/src/lib.rs) skips `total_actions`
   in serialization. Check that derived list separately against the
   observed execution and independent recomputation. Any unaccounted
   transform of the search input blocks issuance.
4. Stage the validated packet in a fresh private directory. Bind the
   exact input bytes to the retained record. After checking, recompare
   the bytes, tools, files, edges and program, including paths whose
   resolution could have changed. Accept only the result of this
   checker process on this input. A sender-provided expected digest
   has no authority. There is no public packet-import path.

Use the [collector's encoding](../../spock/crates/spock/src/certified_run.py)
for identity and capture. Structured digests use SHA-256 of compact
JSON with sorted keys, ASCII escaping and unchanged array order. Use
lowercase hex. Hash raw streams and the exact staged file as bytes.
Reject duplicate keys, floats, unknown fields, lossy decoding and type
coercions before comparing. Nested AST, IR, state and request payloads
require the full domain decoders and independent equality checks.
JSON Schema validation alone cannot establish these conditions.

| Field | Independent source and check |
| --- | --- |
| `requested`, `observed` | Compute the two identities separately. Require exact equality to the parent expectation, including `entry`, `model`, `run`, tool pin map digest and effective settings digest. |
| `sources`, `graph`, `bindings` inside each identity | Hash respectively the file map, `[entry, files, edges]` and `[model, program.consts, program.types]`. Confirm the latter against the exporter binding event. |
| Top-level `graph`, `program` | Full frozen inventory export and the child's serialized IR. Compare with the graph read for lowering and independent IR. Normalize only the specified root-relative file names. |
| `options` | Compare ordered pairs to B3's independent reading of the original parent arguments. Include them in the exact input byte binding. |
| `settings`, `capture` | Require the literal one-worker VM settings. Bind the collector's `[argv, env, pins, SHA256(stderr), SHA256(stdout), exit]` to the parent observation. This `argv` belongs to the search child. |
| `requests`, `mandatory` | Use the [Rust request types](../../spock/crates/spock_report/src/evidence.rs). Reconstruct the effective order and sites from selected declarations and IR. Repeated names keep distinct occurrence and setting position. No command-line binding overrides. |
| `cached`, `unchecked`, `distinct`, `kind`, `exit`, `name`, `origin`, `cover`, `rows` | Project the observed outcome and retained evidence only. A witness carries its observed identity. Compare every field against the independent record. |

### Parent invocation

B3 retains the original arguments before [strict dispatch](../../spock/crates/spock/src/certified_strict.rs#L654-L657)
filters the collector arguments. Encode every parent option in order as
`[name, value]`, stripping leading dashes and using the empty string for
a bare flag. Keep written values and repetitions. Exclude the executable,
subcommand and positional file. For example, one strict selection has

```json
[
  ["experimental-certified-run", ""],
  ["experimental-require-certification", ""],
  ["model", "two_procs"]
]
```

Check the full list against the retained arguments before handoff and
again on return. Reject unsupported or ambiguous parsing. Never insert
defaults, child flags or `experimental-certify`. That proof-only option
conflicts with engine-linked search. The classifier must admit the actual engine-linked call.

### Semantic check by f0029

Use `Scope.Invocation` with `requested.model` and `options` unchanged.
Require `Scope.Bound` and check the admitted inventory against the
frozen graph, exact program, selection, domain and policy. For each
effective request in order, retain the Rust occurrence and setting
position. Check `origin.setting.site` against the resolved function's
IR declaration span. Independently derive `Scope.OccId` from the written
request (list, entry, index, path and request span) in the graph.
Check the correspondence by position and resolution. Repeated requests
can share a declaration while having different written spans.

This slice has no assumptions, strengthening, constraints, step,
temporal, refinement or fairness claims. B3 records the executed
`program.model.deadlock` boolean even when the source omits the setting.
The [decoder and kernel](../../formal/experimental/f0029/RustSearchPacket.lean)
require the exact ordered `mandatory` array, even with no generated predicate.

| Executed policy | Mandatory checks in order | Permitted packets |
| --- | --- | --- |
| `false` (Lost Update, transaction commit) | `["initialization", "type_checks"]` | B1 closure, engine 0, or B2 named invariant replay, engine 12 |
| `true` (handshake defaults to enabled) | `["initialization", "type_checks", "deadlock"]` | B1 closure, engine 0, or B2 mandatory deadlock replay, engine 11 |

Changing both the policy and the list can satisfy the schema. The
parent compares them with the retained execution. Lean separately
requires the source, Scope binding, translation and IR to agree.
Engine exit 11 with a nonempty chronological trace, matching origin,
empty cover and empty name is the only deadlock packet. The strict
parent withholds certification on the accepted installation. Only the
isolated replay candidate seals a `deadlock_replay` graph pin into the
checker manifest. It also requires the exact `halt.spock` selection and
the reviewed export. This admits a proof attempt. Issuance still requires
the response from `Run.verified` on this invocation’s packet. A guard
fault is an error, never a deadlock.

The strict exit 15 for unreviewed enabled closures applies only within
the explicit-invariant capture slice. The existing
[input filter](../../spock/crates/spock/src/certified_strict/search/input.rs#L150-L170)
returns 150 before capture for excluded inputs, including models with
no explicit invariant or with temporal claims. Changing that behavior
is outside this milestone.

Keep the engine's tagged `Struct` values throughout transport. Follow
[the lossless decoder](../../formal/experimental/certified/CertifiedRun/Driver.lean)
for every row. Establish the IR facts and the correspondence under
`Lowering.bk` before using the mapped states. The proof-only
`Finite.Data` serialization has a different type and supplies no evidence
of the Rust path.

* **B1** consumes `cover` in capture order. Require a nonempty,
  duplicate-free cover with cardinality equal to `distinct` and no
  failure rows. Derive the checked tree from exactly those states.
  Pass the corresponding source states to `SourceSem.checkSafe`.
  Prove coverage of all starts and successors and every required check.
* **B2** replays the decoded chronological IR `rows` directly against
  the executed program, from initialization to failure, including repeats.
  Prove a legal start, legal edges, a clean prefix and the first failure.
  Pass the corresponding source values in that order to
  `SourceSem.checkReplay`. Reverse the mapped trace exactly once for
  [F0029 newest-first replay](../../formal/experimental/f0029/FiniteVerdict.lean#L49-L54).
  For a named violation, derive the first false slot by checked evaluation with fault priority.
  Check the generated prefix and translation's occurrence-to-slot map.
  Require `Binding.reads` at that physical slot to identify the same
  written occurrence. Match its resolved declaration and qualified name
  against the observation. Never select the first key matching a name.
  Reject any ambiguity or disagreement across the three replays.
* **Mandatory replay** requires the same clean path, all predicates true
  at the final state, no terminal predicate, and a successful empty
  expansion. A self-loop is a successor. Check `Binding.reads .deadlock`,
  production `replayDead`, the F0029 failure and independent
  `SourceSem.checkReported` on that trace. Derive unsafety directly.
  The F0020 safety implication only runs in the forward direction.

Emit `claim.json` only after the checked endpoint establishes **all**
links for this packet, including `Scope.Bound`, the source verdict,
F0020 and the applicable B1 or B2 proof. Partial checks leave no claim
file. Return the input byte digest, nonce and model. Return the checked
entry count for a closure or the checked qualified name, zero-based
occurrence, zero-based slot and trace length for named replay. A mandatory
reply contains only `kind = deadlock` and `traceStates` in its result.
B3 compares
these to the captured subject and checked request mapping. Counts and
echoed hashes cannot replace a proof indexed by the actual rows.

The engine-linked deadlock report uses `vrai.evidence-report/2` and a
`mandatory_violation` summary with source scope, deadlock obligation,
origin, trace digest and checker receipt. Only this mandatory row is
refuted. Retain its raw, unvalidated engine observation separately.
Named claims and other mandatory checks remain uncertified. A fully
checked violation yields strict exit 1. Raw exit 11 alone earns nothing.
Existing reports and the proof-only certification transport retain v1.

### Acceptance cases

| ID | Required observation |
| --- | --- |
| B3-01 | Installed opt-in search of unchanged `one_proc` returns engine exit 0 and three retained states. Only full B1 acceptance yields strict exit 0. Removing a required state and adjusting the count fails. |
| B3-02 | Unchanged `two_procs` returns raw exit 12 and five chronological states. B2 must establish `State::no_lost_update`, occurrence 0, slot 0, for strict exit 1. Reject a skipped edge, other trace, wrong origin, predicate or slot. |
| B3-03 | Swap selections, alter a guard at equal state count, change an import edge, reuse an old nonce, change settings or forge the IR, engine report, public output or exit. Drop, reorder or replace parent options with child or proof-only options. Reject even with fresh envelope hashes. |
| B3-04 | Exercise repeated names with a distinct intervening request. Reject a dropped occurrence, reordered keys, ambiguous origin, swapped declaration and request spans, altered position or generated offset, or missing `type_checks`. Leave unrelated claims unproved on failure. |
| B3-05 | Withhold each link in turn, including scope admission, the source verdict and F0020. Stop the search or kill the verifier. Require no `claim.json` and no certification. Preserve the observed engine tier. No second search or strategy switch. |
| B3-06 | Run installed positive and corruption controls in CI. Measure ordinary Rust with the feature off, collection overhead and full verification separately. Preserve ordinary output, exits and the performance gate. |
| B3-07 | Run [`closure-schema captures`](../../formal/experimental/deadlock/justfile) on the five fresh capture directories. Validate enabled and disabled packets under Draft 2020-12. Reject a missing, substituted or reordered check, a changed IR policy alone and enabled invariant replay even with the matching inventory. |
| B3-08 | Replay the three states of `halt.spock`. Reject a changed origin, missing or reordered step, disabled policy, named slot, downgraded version or guard fault at the same final state. |

Exercise custody controls against the original retained observation and
semantic controls against the checker. Preserve the engine exit separately
from the strict result. The [installed gate](f0029-rust-capture.md) defines
the current exit behavior and the trust boundary for issuing a claim.
