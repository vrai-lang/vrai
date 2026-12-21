# Die Hard execution and receipt readiness (#602)

Experimental diagnostic for F0029. **Rust found a named invariant violation.
Neither strict route issued evidence.** The unchanged model enables deadlock
checking by default. It reaches a state with four gallons in the big jug
and available successors. Treating this as a deadlock, dropping the enabled
obligation or moving the named predicate to slot zero would change the claim.

## What ran

The [source](../../spock/specs/die_hard.spock) is the same 1,209 bytes at the
current corpus pin `f43eaed74`, this branch's base `7631048d0`, and both
revisions below (blob `2e4d0708368ff7b48338ab37c4e4209b6868a46d`). Each
observation used a fresh root with that one file, entry `die_hard.spock`,
root `.`, model `die_hard`, no imports, no overrides and no config. The
source has no explicit expectation, fairness, terminal, assumptions,
constraints, step properties, temporal properties or refinements.

| Pin inspected | Installed Rust observation | Strict result |
| --- | --- | --- |
| [Deadlock](https://github.com/vrai-lang/vrai/tree/a8dd87b006bbe62a1eb76a6229ab186b97841c04) | Predecessor `a4f723405d01e7d289e1997a55238dc1d597bac9` | 15, incomplete. Engine 12 and exact public trace retained, evidence null. |
| [B0](https://github.com/vrai-lang/vrai/tree/cd26ecc945029b9f5f5d86f511768581bd6c6051) | Installation with matching `cd26ecc94` Rust sources | 150, evidence failure. Outside explicit invariant capture slice, engine and evidence null. |

I compared the installations' regular tracked `spock/` source files with
the two Git trees and hashed the executables. This establishes the inputs
compared here, without independently attesting the builds. A fresh
`a8dd87b00` build stopped before compilation at the shared Cargo guard lock.
Its strict result below is a **source prediction**. The two intervening
commits address enabled-through-bind and refinement capture. Neither applies
to this IR. The parent refusal and continuation walker are byte-identical.
No Lean execution, staged packet, proof, receipt or coverage gain is claimed.

| Installation | spock SHA-256 | surface_ast_dump SHA-256 |
| --- | --- | --- |
| Deadlock predecessor | `ad6cd781425e2762142bce7db80414fd32fb4aacb74699b2a9453f94846f9d5b` | `daebb151dd475fc02a4af6abcecf0294d576c984215b59ac8b76050266a467ec` |
| B0 | `52d1d1e6d8067f029db2fe91ba9f419a7405f703984915a4581ecd149296fdbb` | `bd77e94a508a2be27cdb5da20a3243b6ba911bb716887b0af9ec70f54e0ac4e9` |

For the ordinary execution I used the [frozen child settings](https://github.com/vrai-lang/vrai/blob/a8dd87b00/spock/crates/spock/src/certified_strict/search/input.rs#L297-L329)
with a diagnostic capture ID. The VM ran locally with one worker, plain
seen set, expectation ignored, packing, SROA, flat layout, GPU, cache,
COI, POR and progress off. No distinct-state or memory limit was supplied.
The separate strict probes used both experimental certification flags
and the explicit model. Strict generates its own invocation ID.

Two runs per installation agreed on exported AST, settings, loaded IR,
executed IR and ordered tagged trace. Further paired runs checked the public
and private rows, action IDs, arguments, stats, strict refusals and report digests.
The capture sequence was two empty edge reads, input, execution, result,
IR. No cover rows or unchecked claims. The independent IR export matched
the executed program. The production continuation flag was false and no
action contained `Step::Bind`. This is diagnostic #608 eligibility. Neither
strict invocation got as far as a packet-bound order check.

## Ordered witness

All ordinary runs returned **12**, `InvariantViolated("State::not_solved")`.
The public report had depth 7, 73 generated, 14 distinct and cumulative
counts `[1,3,6,8,10,12]` by completed depth. The expected outcome was
`ok`, with `passed=false` and `expectation_matched=false`. Seven trace
states are distinct from the search count. Each argument list was empty.

| Row | big | small | Observed action | Unique matching source arm (one-based, derived) |
| ---: | ---: | ---: | --- | --- |
| 0 | 0 | 0 | null | Initial state |
| 1 | 5 | 0 | State::next | 2, fill big |
| 2 | 2 | 3 | State::next | 6, pour big into small |
| 3 | 2 | 0 | State::next | 3, empty small |
| 4 | 0 | 2 | State::next | 6, pour big into small |
| 5 | 5 | 2 | State::next | 2, fill big |
| 6 | 4 | 3 | State::next | 6, pour big into small |

I compared each edge with all six [source alternatives](../../spock/specs/die_hard.spock#L19-L34).
Arms 1–4 overwrite small with 3, big with 5, small with 0 or big with 0,
respectively. Arm 5 sets big to the smaller of the sum and 5 and subtracts
the gain from small. Arm 6 does the converse with capacity 3. These are
inline choices with two pure calls to `min`, without quantified enumeration.
Both ranges hold on all seven states. Only the last violates `big != 4`.
Emptying big there gives (0,3), so a successor exists even ignoring self-loops.

### Digest boundaries

SHA-256 over the bytes named below. JSON uses sorted keys, compact separators
and ASCII escaping. The corpus path and strict entry differ by design.

| Input | SHA-256 |
| --- | --- |
| Raw source | `6538cac8140ca5a99eb225a1aac9dc9526860570fcf912db02e4b9f5b4cbb8d7` |
| #586 inventory, list of [specs/die_hard.spock, raw hash] pairs | `9b151d7fd6fe7e1d38d07c4355751424d5d7f92896f8492623d3f4c5fc9f5439` |
| Strict files map, entry to text | `0a3917378dae01b1d2480f3c4d100c65182586c9da8308afa2f910d1abec94c9` |
| Strict graph [entry, files map, empty edges] | `8c35fefa2d0bc3a9c7366953babd4d83cb09ce6954b27d63c337fdb973df46c8` |
| Exported inventory graph including AST | `22c7dc5e08b8a385da672a9e946743b91006278dc82e2a6bca33b00f47d7cad7` |
| Bindings [model, program.consts, program.types] | `a33239ba0f661d74b580a61ebbbf3e23282efc7f603b5ba28a3f04ef28570520` |
| Result settings | `f26a79a271e3f697bdcbd0134751c63fe69354016cca4275f82ec88d556bae72` |
| Executed program | `aca1574fa1d0f6486b40b054b5e6c50f247f33cae5cc521ba0de0ddff154c0e3` |
| Projected chronological rows, each `{"Struct":[0,[{"Int":big},{"Int":small}]]}` | `b159b296ea7ffadd825e5f5e6cdbfef0bcca95a41c7cb4bc38d154d59ed19a72` |

The last digest applies the packet row projection to the retained values.
The actual packet would additionally bind the run, tool pins, options,
capture streams, exit, request inventory and witness origin. No fixed
diagnostic ID or digest above can stand in for that custody chain.

## Request and physical slot

Reconstructed from the observed IR and exported source using
[request_keys](https://github.com/vrai-lang/vrai/blob/a8dd87b00/spock/crates/spock/src/certified_strict.rs#L608-L678).
There is exactly one resolved request. Spans are zero-based half-open UTF-8 bytes in file 0.

```json
{
  "key": {
    "model": {"entry":"die_hard.spock","binding":{"model":"die_hard","bindings":{}}},
    "kind": "invariant",
    "name": "State::not_solved",
    "specialization": [],
    "occurrence": 0,
    "origin": {"setting":{"site":{"file":"die_hard.spock","lo":996,"hi":1053},"position":0}}
  },
  "resolution": "resolved"
}
```

* Model [1104,1208), init action 0 [397,462), next action 1 [468,990).
  Function 0 is `min` [315,378). IR invariant list element **0** names
  function **1**. The function number has no role in slot arithmetic.
* Invariants is model entry **2**, setting [1173,1206). The occurrence
  is list index 0, path segments `State`, `not_solved`. Both the written
  path and expression occupy [1187,1204). Preserve them separately from
  the declaration site used by Rust.
* Range occurrences are field 0 site 0 [287,292) and field 1 site 0
  [305,310). [Scope.slots](https://github.com/vrai-lang/vrai/blob/a8dd87b00/formal/experimental/scope/ScopeIdentity.lean#L103-L110)
  gives **[generated, request 0]**. The two bounds share one conjunction
  at slot 0 (`stateBounds` in `ModelResolve.lean`, `SemSystem.lean`
  and `Tr.typeOkOf`). `Machine.Source.index` and `CertifiedRun.claims`
  both add the optional generated prefix. Thus the required physical
  failure is **predicateFalse 1**, naming request 0. This is a derivation
  from the rules, pending an actual kernel check.
* Deadlock is absent in the source, enabled in the program. Required
  checks in wire order are `["initialization","type_checks","deadlock"]`.
  The target result would be `.invariant "State::not_solved" 0 1 7`.
  It would establish neither safety nor a deadlock result.

## Refusals and remaining proof obligations

The pins are separate implementations. The first refusal prevents the
later checks from running. The rest are independent code constraints or
unproved obligations, never inferred test passes.

### Deadlock revision a8dd87b00

1. **Parent.** The invariant-only shape fits `search/input.rs`. The observed
   name, empty cover, exit 12, nonempty trace and widths fit `observe.rs`.
   [search.rs lines 82–103](https://github.com/vrai-lang/vrai/blob/a8dd87b00/spock/crates/spock/src/certified_strict/search.rs#L82-L103)
   only allows an enabled closure for the pinned handshake or an actual
   enabled deadlock for the sealed halt selection. A named violation
   returns incomplete 15 after recheck, before staging, with the reason
   “no reviewed deadlock-enabled replay for this installation, source and outcome”.
2. **Transport.** [packet.rs](https://github.com/vrai-lang/vrai/blob/a8dd87b00/spock/crates/spock/src/certified_strict/search/packet.rs#L111-L175)
   independently requires `!model.deadlock` for invariant rows. The
   [documented schema](https://github.com/vrai-lang/vrai/blob/a8dd87b00/docs/research/f0029-rust-evidence.schema.json#L85-L122)
   allows only ok or deadlock when enabled. This schema is a separate
   conformance check. Packet and claim v2 here designate deadlock failure
   (exit 11, empty name), not any enabled search.
3. **Lean input.** [RustSearchPacket.lean](https://github.com/vrai-lang/vrai/blob/a8dd87b00/formal/experimental/f0029/RustSearchPacket.lean#L108-L170)
   rejects “unsupported enabled invariant replay” in `decode`. Independently,
   `Observed` requires false for the invariant branch. Both executable
   readiness and the kernel components consume these checks.
4. **Provider and production proof.** After readiness and the order check,
   [proof_plan](https://github.com/vrai-lang/vrai/blob/a8dd87b00/formal/experimental/f0029/rust_search_check.py#L91-L116)
   restricts enabled dispatch to the two reviewed selections and exports.
   Even directing this input to the scalar template would fail.
   [RustScalarAlign.lean lines 29–47](https://github.com/vrai-lang/vrai/blob/a8dd87b00/formal/experimental/f0029/RustScalarAlign.lean#L29-L47)
   requires core invariant count equal to request count and index `0+i`.
   This input needs 2 versus 1 and `1+i`. The optional `claimsOf` shortcut in
   `RustSearchInventory.lean` also needs zero generated predicates. The
   general `align` already supports the prefix.

### B0 revision cd26ecc94

1. **Before search.** [Inputs::load](https://github.com/vrai-lang/vrai/blob/cd26ecc94/spock/crates/spock/src/certified_strict/search/input.rs#L145-L185)
   requires disabled deadlock. Rust inventory, Lean `decode` and
   `Observed` hardcode only initialization and type checks. A correct
   three-check inventory fails even though this version's Rust invariant
   packet arm has no separate disabled-policy guard.
2. **Source selection.** `B0V1Select` decodes before checking continuation
   and choosing a provider. [B0Source.lean](https://github.com/vrai-lang/vrai/blob/cd26ecc94/formal/experimental/f0029/B0Source.lean#L41-L82)
   requires three items. The free helper brings the count to four.
   Independently it requires Boolean fields, an explicit false deadlock
   setting and full Boolean assignments. Bounded integer fields, integer
   literals and comparison, six alternatives, spread updates, locals,
   helper calls, conditional and arithmetic are outside this grammar.
   [B0V1Packet.aligned](https://github.com/vrai-lang/vrai/blob/cd26ecc94/formal/experimental/f0029/B0V1Packet.lean#L27-L44)
   also explicitly requires disabled deadlock. Its `components` needs a
   selected `SpecB0` within installed bounds, production, row validation,
   projection and source acceptance. `B0V1Statement.Layout` requires
   disabled policy, no generated checks and request-only slots.
   `Verdict`, `B0V1Source.Matches` and Rust `acceptance.rs:93–94` for
   `Contract::Source` all require occurrence equal to slot.
3. **Recording fallback.** Only a grammar exclusion permits recording.
   Budget exhaustion or a failed source proof cannot fall through.
   [RustSearchLinks.align](https://github.com/vrai-lang/vrai/blob/cd26ecc94/formal/experimental/f0029/RustSearchLinks.lean#L39-L48)
   requires disabled policy in Scope, IR, translation and core.
   With four items, [proof_route](https://github.com/vrai-lang/vrai/blob/cd26ecc94/formal/experimental/f0029/rust_search_check.py#L112-L122)
   selects the legacy instance plan. The switch to `record` at lines
   206–208 applies only to the three-item shape. The instance schedule
   (`RustSearchActions`, `RustSearchDispatch`) assumes a two-action
   dispatch structure. `InstanceRustInputs.noOffset` and
   [InstanceRustInventory](https://github.com/vrai-lang/vrai/blob/cd26ecc94/formal/experimental/f0029/InstanceRustInventory.lean#L11-L22)
   require no generated prefix. The alternative three-item recording
   template would also be unsuitable. `RustSearchProjection.confirm`
   requires empty references, whereas both pours call the free helper.
4. **Contract boundary.** B0's versioned claim/2 authenticates the
   issuing contract (`vrai.b0-source/1` or `vrai.recording/1`) against
   the process. This differs from the deadlock branch's meaning of
   claim/2. Preserve both distinctions when reconciling the pins.

### What can be reused, and what still needs proof

* Retain the frozen source, file and edge checks, tool seal, private
  events and public renderer comparison. `Staged.check` compares each
  typed row with the retained child, then the packet and bytes, before
  and after verification. Keep the executed-program and packet digests
  and independent Lean continuation test. No replay substitutes for
  authenticating the actual run.
* Use [prepare and loadInputs](https://github.com/vrai-lang/vrai/blob/a8dd87b00/formal/experimental/f0029/RustSearchLinks.lean#L178-L202)
  as the checklist. Still unmeasured are plain Surface acceptance,
  engine-linked Scope admission, recording, effect discipline, production
  translation, IR load, F0020 lowering equality, `Machine.produce`,
  `Finite.ready`, complete alignment and independent source agreement.
  `Frame.selectInput` and `Frame.parseInput` accept an empty domain list.
  `Machine.walk` in `ModelBlocks.lean` handles alternatives and local statements.
  These definitions give reasons to try the existing machinery. No
  successful reduction for this graph is assumed.
* Reuse `requiredChecks`, `Links.deadlockPolicy`, `alignOne` and `agrees`.
  They connect mandatory inventory, resolved declarations, written sites,
  generated prefix, physical assignment and enabled policy across readers.
  Reserve `Blocked.dead`, `Blocked.translated` and `accept_deadlock` for
  actual exit 11. No closure or exhaustive deadlock proof is needed to
  exhibit a reachable invariant failure.
* [validateRows](https://github.com/vrai-lang/vrai/blob/a8dd87b00/formal/experimental/f0029/RustSearch.lean#L230-L254)
  (B0's `RustSearchValidation`) already separates request from slot.
  Use chronological IR `replayB` at index 0, including initial membership,
  clean edges and first false predicate. Preserve integer field order
  through `sourceRows`, `coreRows` and `sameRows`. Only `traceOf` reverses
  core rows for final-state-first replay. Require `Witness.replayNamedInvC`
  at slot 1, `Finite.diagnose` and `Finite.accepts` with clean prefix,
  `SourceSem.namesSlot` and `checkReported`. The latter requires both
  source replay and engine naming. Fault priority can differ between
  these readings. A mismatch must withhold evidence.
* Keep the kernel row proof and production proof joined by
  `Components.establish`. The scalar sweep checks the real call order,
  pending work and reference map. `RustScalarEstablished` joins both
  passes. [Run.verified](https://github.com/vrai-lang/vrai/blob/a8dd87b00/formal/experimental/f0029/RustSearchVerify.lean#L13-L25)
  rereads the capture and requires kernel equality and an axiom audit.
  B0 uses the provider's `packetContract%` at the corresponding endpoint.
  Under `Established`, `Established.receipt` yields `ReceiptFor`,
  `ReceiptFor.source` retains the exact diagnosis and `ReceiptFor.production`
  yields `ElabUnsafe`. A readiness proposal alone issues nothing.
* After proof, preserve import and proposal equality checks, exact claim
  hash, process, input, model and run checks. Rust `accepted` checks the
  reported name, occurrence, position, length and exit. Its general slot
  delta check admits 0 or 1, so exact assignment must come from the
  checked proof. Use the existing predicate violation with trace digest
  and packet receipt. Engine initialization is established. Other engine
  obligations and all certified-tier mandatory checks remain stopped at
  failure. Only after report assembly could strict return
  `certified_violation` (1).

## Smallest proposed changes for consideration

1. Keep B0's statement intact. For a reviewed generic recording profile,
   carry the enabled mandatory inventory through the parent, invariant
   packet, schema, decoder and `Observed`. Require exit 12, exact origin,
   nonempty named trace, no cover, unchanged policy and an eligible
   installed provider. Keep other unsupported enabled results withheld.
   Bind the profile unambiguously in the sealed installation and reply.
2. Select by supported structure and outcome. Prove the checked edge map
   for the real helper calls using `RustSearchEdges` and the scalar sweep.
   Derive count and index from the generated prefix and prove the full
   translated predicate list. Retain the existing row theorem, production
   endpoint and receipt. First measure the remaining proof obligations
   before proposing changes to any evaluator. No model allowlist, source
   rewrite, additional issuer or new search algorithm is needed for this plan.

### Proposed negative controls

These are test designs. None was run as a certification test.

| Perturbation | Required rejection |
| --- | --- |
| Disable deadlock in only one layer, change absent to explicit true without rebinding, drop or reorder mandatory checks | Reject the stale source identity or policy and inventory mismatch. |
| Replace exit 12 by 11, relabel as deadlock or closure, attach a cover, omit the name or origin | Reject the inconsistent observation or packet before dispatch. |
| Substitute the path for the declaration span, change model entry, occurrence, position, function ID or action site | Reject declaration, occurrence or action alignment even if the displayed name matches. |
| Assign slot 0 or 2, omit either bound, split bounds into two slots, or place the named predicate first | Reject generated inventory, slot reading or exact diagnosis. Check a zero-prefix control separately. |
| Reverse rows, swap fields, truncate before failure, insert an impossible edge, make a bound fail or introduce an earlier fault | Reject custody first. With independently constructed test inputs require the corresponding replay or priority check to fail. |
| Supply a different legal witness with a fresh digest | Reject against retained engine rows even if semantic replay would succeed. A source-level alternative checked edge by edge is (0,0), (0,3), (3,0), (3,3), (5,1), (0,1), (1,0), (1,3), (4,0). |
| Remove a helper edge, insert a bind in an unchosen branch, substitute a different run, tool seal, provider tag or claim version | Reject reference equality, #608 containment or process custody respectively. Never retry a failed proof under a weaker contract. |

The next diagnostic, if approved, is an exact guarded run at the deadlock
pin and a measurement of the outstanding proof premises in isolation.
There is no admission or issuance change in this report.
