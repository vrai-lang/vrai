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
