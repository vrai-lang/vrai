# F0029 scalar scope and replay, Block 1

**CP4 decision for #602.** The independent scope can cross a real loaded
frame at either offset without changing the frozen library. On the
unchanged Die Hard graph, executed IR and seven recorded rows, the kernel
accepts the four named checks at occurrence 0, slot 1. The earliest open
language question is whether every accepted lexical link and every strict
helper argument survives production and independent evaluation, including
unused arguments that fault.

Everything here is downstream of `e54779372`. No selection, installation,
receipt or new public verdict is enabled. The intended consumer is the
isolated strict search verifier. The ordinary checker, graph and IR
identity, unique production, budgets, observed engine result, complete
packet checks and a reviewed issuing theorem remain required there.

## What is established

1. [Inventory](B1Inventory.lean) traverses a single file, one state,
   implementation and model, using the actual invocation. It accepts the
   enabled default or written true, and retains declarations, paths, use
   sites and ordinals. Header.restore applies Scope.restore_exact.
   [Scope](B1Scope.lean) runs on source syntax. The scope_source theorem
   allows the entire lowered field to change. The pass has no input for
   the claimed result. The current 127 recursion parameters are local
   traversal limits, with no installed resource or completeness claim.
2. [Agreement](B1Agreement.lean) obtains the independent frame through
   SourceSem.load. It enumerates the direct bound sites from the frame's
   own fields and checks its resolved requests, selected file, empty
   assumptions and exact DeadlockId, including entry and span. Both paths
   use the same Site projection. Outcome.agrees remains mandatory.
   [accepts_sound](B1Cross.lean) gives both the syntax result and the
   independent Agreement. The generated prefix has length zero or one.
   Multiple direct bounds share slot zero. Agreement.named recovers the
   full written occurrence at δ + i, including a duplicate's own ordinal.
   The four duplicate fixtures cross both offsets with both policies.
   All ten coherent mutations pass ordered and the earlier effective
   policy and key test. The new crossing rejects four duplicate site
   swaps, four policy changes and two bound-order swaps.
3. [Lexical resolution](B1Lexical.lean) reads let initializers before
   extension, resolves actuals at the caller, starts a helper with its own
   formals and only preceding signatures, and keeps field labels separate.
   extend_sound proves latest binding, preservation of other lookups and
   same-sort shadowing. The executable controls check token and binder
   spans for both pours, nested calls, block exit, a shadowed formal and
   shorthand. The forward helper and cross-sort cases reach the lexical
   stage and fail there. The ordinary acceptance of a forward helper in
   the preceding feasibility study remains a separate observation.
   These tests do not prove substitution or the producer schedule.
4. [Comparison](B1Fuel.lean) takes the maximum action depth of init and
   next in both emitted models. It counts the positions visited by the
   existing normalizer, including a return leaf. The fixed theorem proves
   saturation under any further fuel increase. Lift failure still fails.
   This says nothing about completeness of liftFuel or modelEq. The
   40-arm example has depths 2 and 40. At 32 comparison fails, at the
   derived 40 it passes. A list-map implementation reached a nonreducing
   well-founded fixpoint even on one return. Mutual structural recursion
   passes both closed kernel controls. Profile transfer retains the
   pointwise ModelEquiv result separately in compared. The order check
   stays outside the profile in FeasRows.Compared and Named.check.
5. [Named failure](B1Named.lean) uses one chronological IR list. The
   translated and finite checks see the same reversed coreRows. The
   source check sees only sourceRows of that list. The site at the given
   ordinal fixes owner, member and slot. required projects all four
   positive checks. check_refuses takes a disjunction of local faults.
   raw_refuses uses an error of IR successors on the last IR value.
   translated_refuses adds a clear final step bit to the stock replay.
   finite_refuses independently uses Finite.diagnose on that same core
   value. machine_fault transports a machine fault through the existing
   Checked.successors proof. source_refuses uses a faulting step of the
   loaded independent context on its own last value, for any candidates.
   None of these arguments asserts that IR and source faults coincide.

| Recorded trace | Stock translated | Four checks and scope | Interpretation |
|---|---|---|---|
| die_hard | pass | pass | Named violation, six final candidates |
| both | pass | pass | False invariant and empty expansion, named only |
| require | fail | fail | True invariant and empty expansion, deadlock only |
| conflict | pass | fail | Engine names the invariant, expansion faults |
| enabled, mixed | fail | fail | One success plus fault in either order |
| only | fail | fail | Fault without success |

[B1ReplayKernel](B1ReplayKernel.lean) checks the first, second and fourth
rows by kernel reduction on quoted values. [Controls](B1NamedControls.lean)
run all seven and reject a dormant bind, an incorrect ordinal and an empty
trace on each positive. SourceSem.checkReported includes both diagnosis
and engine naming. A successful named check makes no claim about global
deadlock freedom, minimality, fault positions or first-event agreement.
Graph export, VM capture, parsing, decoding and quotation connect these
typed examples to bytes. Those operations remain outside the proof.

## Repeated bounds cost

[bounds.py](bounds.py) exports two actual cycles. The VM observed 20
distinct states and 21 generated in each. The [untimed checks](B1WidthControls.lean)
verify the ready core, comparison, independent crossing, start, every
edge including wraparound, and false at both −1 and width. The timed
[batch](B1Repeated.lean) produces the core and kernel-checks the generated
slot-zero predicate on 20 different environments at the high end of the
range. Each row tests membership in the emitted range set. Each width
uses one fresh guarded process and one decide +kernel equality.

| Width | Values tested | Wall seconds | CPU seconds | Peak bytes |
|---:|---|---:|---:|---:|
| 256 | 236 through 255 | 1.529 | 1.492 | 1,339,998,208 |
| 1,024 | 1,004 through 1,023 | 4.491 | 4.472 | 2,280,439,808 |

One sample per width includes startup, imports, quotation, shared
reduction and proof checking. The shared batch module was built once
outside those timings. A full installed cover also pays for the other
representations, tree checks and process boundaries. Do not extrapolate
from one range construction at 4,096. Keep the cap open until a paired
installed cover measurement, including separate proof chunks.

## Reproduction

Use the [justfile](justfile) in this directory, in table order. Supply
absolute paths. Use the OPS-96 root and its install, a clean private
output directory distinct from the library, the deployed lane guard,
stock Lean 4.37.0 and the merged compiled library for cd26ecc94 described
in the [feasibility notes](../b1feas/README.md). Each probe copies only
its own module to the output directory and runs the lane guard with one
worker, 16,384 MiB and warnings as errors.

| Recipes | Arguments | Purpose |
|---|---|---|
| inputs, bounds-inputs | install out | 40 feasibility roots, seven scope controls, two width cycles |
| known-input | install out [source] | Public regression only, optional absolute source path |
| freeze | root out | Compare frozen files and both installed libraries against the accepted freeze |
| inventory, scope, known | lane lean lib out | Source maps, mutations and lexical evidence |
| replay, bounds, audit | lane lean lib out | Comparison, named checks, width measurements and compiled dependency walks |
| freeze | root out | Repeat after verification |

The separate original `jugs` artifact had no available path or pin. The
known-input default instead transforms the public water-jug example by
renaming the model and adding a topologically ordered helper with a
shadowed argument. Its digest is
`81d1a29c164b11020487102fa651a87310625054cedaba5eadff4f9abe0d9650`.
The general runner prints the binder pairs without any model-specific
rule. The unchanged Die Hard example is checked separately. Neither is
a blind test. Reserve that input for a fresh independent author.

[B1BlockAudit](B1BlockAudit.lean) walks six compiled roots using the
existing inventory tool. Zero legacy translator or verifier constants
or imports appeared. The largest walk, Named.check_refuses, visited
14,010 constants and 2,380 imports. The ten axiom reports contain only
propext, Classical.choice and Quot.sound. This is a local dependency
check, with no statement approval or new G8/G9 result.

## Reconciliation plan for a later installation

Use the additive Block 1 head on the cd26ecc94 line as the proof base.
Use a8dd87b00 as the custody reference for an isolated B1 build. Avoid
a wholesale merge. Those heads have two merge bases, 837f399fa and
21efaed4d, and the deadlock line lacks the frozen split of Inputs and
Validation. The deadlock and streaming lines share da4eb0be2. Keep
b521fe3f3 a separate differential build. No part of this plan has been
activated or tested as a combined installation.

| Files and origin | Integration action and required check |
|---|---|
| cd26ecc94, CertifiedRun/Order, Request and Transport, RustSearchInputs, RustSearchValidation, RustSearchRows, RustSearchIR, RustSearchQuotation, ScopeClassify, SemOutcome, B0V1 modules | Keep compiled owners and imports unchanged. Reuse decode primitives, row projections, SameRows and replay facts downstream. Pin Fuel.profile by module, keep Compared.order outside it, prove the executed context is loaded from that program, and require unique production and readiness. Recheck b0-review.json, rust-b0.modules and both library digests before and after. |
| a8dd87b00, RustSearchPacket, RustSearch, RustSearchLinks, RustScalarAlign and RustScalarEstablished | Use the mandatory checks, nonce, origin, exit, cache and unchecked-list conditions as requirements on a new B1 observation and decoder. Its enabled closure needs all deadlock obligations. Its named case needs exit 12, matching witness origin and all four aligned checks. Keep the existing deadlock-only exit 11 and recording proofs on their own route. Do not import the recording or Blocked linkage into B1. |
| a8dd87b00, spock_engine/src/cert.rs and search.rs, spock/src/certificate.rs, certified_strict/order.rs and search/{input,observe,packet}.rs | Carry the executed-program reconstruction, refinement predicate identity, enabled-through-bind refusal and packet-byte recheck together into the isolated build. Compare fresh VM captures before proof selection. Replay nested calls, dormant binds, enabled and refinement fixtures on both outcomes, before and after substitution. Refuse any change in executed identity. |
| cd26ecc94 and a8dd87b00, certified_strict/search.rs and search/{acceptance,checker}.rs, rust_search_check.py, rust_search_stage.py, rust_search_order.py | Keep the frozen parent and its reply validation intact. Stage a separate parent and checker with their own tool pins and module inventory. Dispatch on sealed installation, explicit schema and independent admission. Keep the current enabled-outcome withholding on the old route. B1 refuses failed checks without retry. Test the Rust packet and checker suites, crossed runs, corruptions and both refusal polarities. |
| b521fe3f3, SpockIR/{Eval,Den,BigStep,BindOrder,Mono,Equivariant,SymEval,SymAgree}, Discipline/{Init,Sound}, Lowering/{SimEn,SimS}, ci/experimental/streaming-bind | Run the ordered evaluator separately on identical decoded inputs. Compare ordered candidates, multiplicity, faults and enabledness. Keep #608 even on parity. Adopting its library would require fresh correspondence, dependent proofs, inventories and review. Any claim about first faults or early termination also requires ordered events. |

Use the proposed disjoint triple `vrai.b1-search/1`,
`vrai.b1-search-claim/1`, `vrai.b1-source/1`. The versioned B0 parent
uses search/1 with claim/2 and a bound issuing contract. The deadlock
parent uses search/2 with claim/2 for deadlock and search/1 with claim/1
otherwise. Schema text alone cannot select the verifier. Require each
parent's well-formed packet and reply to pass at home and fail at both
foreign parents, in both directions, even with matching names and slots.
Keep recording/1 in the original installation. Reject changed issuer,
mandatory list, provenance, request map, IR, count, row, proof and nonce.

## Repricing beyond this stop

Estimate **32 to 37 further checkpoints** including installation and
freeze, excluding queue time, independent review and any event migration.
The prior estimate was 34 including the first four. The cross-check and
fuel risks have direct evidence, but grammar freeze, source costs and
Boolean embedding are still open. Installation also needs a dedicated
custody port and a measured chunk budget.

| Further checkpoints | Exit evidence |
|---:|---|
| 2–3 | Freeze the independent scalar contract, cost boundaries, refusal priority and Boolean overlap. Keep helper order explicit. |
| 4–5 | Prove state and value correspondence, range and arithmetic errors, lexical lookup and strict evaluation of unused failing actuals. |
| 6–7 | Derive helper schedules, pre-state updates, requirements and ordered choices without per-model rules. |
| 4 | Close production, readiness, generated and named predicate alignment, both safety directions and replay correspondence under ordinary acceptance. |
| 4 | Derive the executable admission and domain checks and generalize ordinary worklist discharge. |
| 9–11 | Complete provider-indexed closure and failure, custody, packet identity and three-way rejection. Verify an eligible safe sibling and unchanged Die Hard at the installed gate, including corruptions and dependency controls. |
| 3 | Compare repeated and chunked cover costs, set a measured cap, compare corpus outcomes, freeze and transfer independent challenge custody. |

Stop on frozen drift, weakened continuation checks, a model-specific
rule, unresolved binder capture, any need for first-event information,
or failure to preserve exact sites or policy. Block 2 requires a new
decision. Generic substitution, a full TypedOp refactor and blind input
authorship are outside this block.
