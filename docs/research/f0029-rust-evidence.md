# Experimental F0029 Rust search evidence

Proposed interface for [#585](https://github.com/vrai-lang/vrai/issues/585),
pending agreement between m8-driver (B3) and f0029 (B1/B2). The
[approved scope](https://github.com/vrai-lang/vrai/blob/535d36a38/docs/F0029-evidence-producing-elaboration.md#connecting-spock-to-the-replacement-frontend)
and [custody rules](../certified-run.md#custody-and-execution) govern.
Baseline `f19054b8c` on codex/f0029, producer branch codex/m8-driver
at `44a44b5c5`. This proposal changes no command or signed statement.

One installed opt-in invocation selects engine-linked verification
before it runs one fresh explicit search. Its only possible positive
claims are complete safety for that search's selected requests or the
specific invariant failure along its returned state path. This first
slice uses both unchanged selections in [lost_update.spock](../../spock/specs/lost_update.spock).
A capture alone earns nothing. Never retry search, grade an expected
outcome, or substitute a proof-only result, cached answer or other run.

## Required links

Status below describes the baseline. **Partial** means reusable code
exists and the listed gap still blocks issuance. The owners named here
own integration and must identify any missing upstream proof.

| Link | Integration owner | Exists today | What must hold for this run |
| --- | --- | --- | --- |
| Invocation and inputs | B3 | Partial, strict CLI and collector | Independently freeze the selection, nonce, paths, bytes, import edges, tools and effective settings. Run against that snapshot and recheck after verification. |
| Graph and bindings | B3 | Partial, exporter and child input events | Match the full selected Surface export including spans to the snapshot and the lowered graph. Compare concrete bindings, constants and types across exporter, parent and child. Parsing and export remain trusted. |
| Ordered obligations | B3 supplies, B1/B2 check | Partial, Rust request keys retain position. The old Lean reader rejects duplicate names. | Preserve every occurrence, declaration site, generated prefix and mandatory check. Derive the slot from the checked translation. Reject ambiguity. |
| Program and outcome | B3 | Partial, child IR, result, frontier, raw trace and parent exit exist | Compare the exact executed program with the independent lowering. Bind the raw engine result, public JSON, exit and retained rows to one private observation. The engine currently reports a name, without a request index. |
| IR decoding and correspondence | B1/B2 | Partial, `CertifiedRun.Driver`, `SpockIR.decodeVal` and `Lowering.bk` | Preserve IR declaration spans before decoding. Check lossless typed rows and relate each to the same F0029 state, preserving order and multiplicity. |
| F0020 | B1/B2 | Partial, `checkLowering` and its safety theorem exist | Exhibit successful load and validation for the captured IR and corresponding production model. Show IR safety for B1. For B2 separately prove the reported IR execution and failure under [#533](https://github.com/vrai-lang/vrai/issues/533). Failed safety transfer proves no violation. |
| B1 closure | f0029 | Partial, IR cover and `Finite.certify` exist | Prove the supplied cover includes starts and admitted successors, with faults, excluded candidates, requests and applicable mandatory checks accounted for. |
| B2 replay | f0029 | Partial, named replay and finite diagnosis exist | Prove legal initialization, every edge, a clean prefix and the first failure with priority, occurrence and slot. Resolve the actual trace origin. A second path to the same error is insufficient. |
| Source verdict | B1/B2 | Open, [#581](https://github.com/vrai-lang/vrai/issues/581) | Exhibit the independent domain, admission and semantic premises for the same graph, settings and ordered requests. Transfer B1 safety or the exact B2 path and failure to the selected source semantics. |
| Installed acceptance | B3 | Partial, strict reporting exists for the legacy typed-model checker | Check the pinned consumer's exact endpoint, dependencies and axioms over these inputs. Match its result to the frozen inventory and observed engine outcome before issuing. |

The trusted boundary includes the parent and collector, tool identity
and process observation, source parsing, export, serialization and
quotation, and the reviewed checker and Lean kernel. A digest cannot
authenticate historical execution. Semantics of unrestricted inputs,
reductions, fairness and release enforcement remain open under
[#273](https://github.com/vrai-lang/vrai/issues/273).

## Proposed B3 to B1/B2 interface

The [JSON Schema](f0029-rust-evidence.schema.json) describes a private
handoff. Its root describes `rust-run.json` (`vrai.rust-search/1`).
The fragment `#/$defs/claim` describes the success reply `claim.json`
(`vrai.rust-search-claim/1`). These internal versions do not change any
public report version. This is data only. The pinned installation
selects the consumer, proof roots and permitted dependencies. Neither
file names executable code, imports, paths to proofs or a strategy.

### Custody and comparison by B3

1. Before search, pin the CLI, exporter, collector, verifier, proof
   inputs, build revision and toolchain. Generate a fresh 32-byte nonce.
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
   has no authority. No public packet-import path is proposed.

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
| `settings`, `capture` | Require the literal one-worker VM settings. Bind the collector's `[argv, env, pins, SHA256(stderr), SHA256(stdout), exit]` to the parent observation. |
| `requests`, `mandatory` | Use the [Rust request types](../../spock/crates/spock_report/src/evidence.rs). Reconstruct the effective order and sites from selected declarations and IR. Repeated names keep distinct occurrence and setting position. No command-line binding overrides. |
| `cached`, `unchecked`, `distinct`, `kind`, `exit`, `name`, `origin`, `cover`, `rows` | Project the observed outcome and retained evidence only. A witness carries its observed identity. Compare every field against the independent record. |

### Semantic check by f0029

Decode the frozen graph and the exact program, including declaration
sites. Check the selection, policy, domain, request keys and mandatory
checks against each other. This slice has no assumptions, strengthening,
constraints, step, temporal, refinement or fairness claims. Both models
disable deadlock. Include initialization and type checks explicitly.
The schema must never prune additional obligations to fit this slice.

Keep the engine's tagged `Struct` values throughout transport. Follow
[the lossless decoder](../../formal/experimental/certified/CertifiedRun/Driver.lean)
for every row. Establish the IR facts and the correspondence under
`Lowering.bk` before using the mapped states. The proof-only
`Finite.Data` serialization has a different type and supplies no evidence
of the Rust path.

* **B1** consumes `cover` in capture order. Require a nonempty,
  duplicate-free cover with cardinality equal to `distinct` and no
  failure rows. Derive the checked tree from exactly those states.
  Prove coverage of all starts and successors and every required check.
* **B2** consumes `rows` from initialization to the reported failure.
  Preserve every row, including repeats. Reverse once for newest-first
  Lean replay. Require a legal start, legal edges and a clean prefix.
  Derive the first failing occurrence by checked evaluation and fault
  priority. Use the verified generated-predicate offset for the slot.
  Compare the resolved declaration, site and observed qualified name.
  A name lookup that picks the first matching key cannot disambiguate
  repeated requests. Withhold certification if origin remains ambiguous.

Only a successful checked endpoint for the exact packet may yield a
claim. Return its input byte digest, nonce and model. Return the checked
entry count for a closure or the checked qualified name, zero-based
occurrence, zero-based slot and trace length for replay. B3 compares
these to the captured subject and checked request mapping. Counts and
echoed hashes cannot replace a proof indexed by the actual rows.

### Outstanding acceptance cases

| ID | Required observation |
| --- | --- |
| B3-01 | Installed opt-in search of unchanged `one_proc` returns engine exit 0 and three retained states. Only full B1 acceptance yields strict exit 0. Removing a required state and adjusting the count fails. |
| B3-02 | Unchanged `two_procs` returns raw exit 12 and five chronological states. B2 must establish `State::no_lost_update`, occurrence 0, slot 0, for strict exit 1. Reject a skipped edge, other trace, wrong origin, predicate or slot. |
| B3-03 | Swap selections, alter a guard at equal state count, change an import edge, reuse an old nonce, change settings or forge the IR, engine report, public output or exit. Reject even with fresh envelope hashes. |
| B3-04 | Exercise a separate ordered request fixture with repeated names and a distinct intervening request. Reject a dropped occurrence, reordered keys or changed position, site or generated offset. Leave unrelated claims unproved on failure. |
| B3-05 | Withhold a link, stop the search or kill the verifier. Preserve the observed engine tier and withhold certification. No second search or strategy switch. |
| B3-06 | Run installed positive and corruption controls in CI. Measure ordinary Rust with the feature off, collection overhead and full verification separately. Preserve ordinary output, exits and the performance gate. |

Exercise custody controls against the original retained observation.
Also supply internally consistent test observations for semantic
mutations so envelope checks cannot hide a broken proof. A capture-only
review at checkpoint 12 covers the invocation and substituted-model
control. At 16, demonstrate installed refusal and report any missing
F0020 or #581 link. At 24, independent acceptance requires all links,
controls and overhead evidence.

Keep the observed child exit separate from the strict result. Under
[#582](https://github.com/vrai-lang/vrai/issues/582), a known unsupported
scope or unavailable proof capability before checking, a load failure
or an inconclusive search yields 15 with a distinct reason. Missing
required evidence, rejected input, a failed verifier or a contradictory
result yields 150. Neither earns a claim. A proof-only `not_run` report
cannot certify this execution. Keep the existing strict engine-linked
report path separate from the finite-only report version.
