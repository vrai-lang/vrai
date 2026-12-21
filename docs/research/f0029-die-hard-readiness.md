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

### Observation boundary

| Revision | Evidence | Strict result for unchanged Die Hard |
| --- | --- | --- |
| [a4f723405](https://github.com/vrai-lang/vrai/tree/a4f723405d01e7d289e1997a55238dc1d597bac9) | Measured, installed predecessor | 15, incomplete. Engine 12 and exact public trace retained, evidence null. |
| [a8dd87b00](https://github.com/vrai-lang/vrai/tree/a8dd87b006bbe62a1eb76a6229ab186b97841c04) | Source inspection only | Predicted 15 after a matching capture and successful recheck. No result measured at this pin. |
| [cd26ecc94](https://github.com/vrai-lang/vrai/tree/cd26ecc945029b9f5f5d86f511768581bd6c6051) | Measured, installation with matching B0 Rust sources | 150, evidence failure. Outside explicit invariant capture slice, engine and evidence null. |

All ordinary traces, IR exports and executable hashes below come from
the two measured installations. I compared their regular tracked `spock/`
source files with the corresponding Git trees. This checks source identity
without independently attesting the builds. The shared Cargo guard lock
blocked a fresh `a8dd87b00` build before compilation.

Between the predecessor and `a8dd87b00`, the parent `search.rs` has the
same Git blob `d6c78feaa729a082e348561a65d347f76cc641e3` and `order.rs`
is unchanged. The surrounding capture code **did change**. `11dee6f76`
adds the enabled-through-bind refusal and `a8dd87b00` reconstructs the
refinement predicate for refusal-only capture. The measured IR has no
binds or refinements. This explains the prediction without transferring
an execution identity between builds. No Lean execution, staged packet,
proof, receipt or coverage gain is claimed.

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

## Interface decisions for the design lane

These are proposed obligations only. Keep the existing B0 source contract
and its disabled, zero-prefix domain intact. The smallest candidate to
evaluate is the **recording** proof of the existing named violation. A
recording receipt cannot be labeled a B0 source theorem or counted as
structural B1 acceptance.

The cross-check uses [B0V1Packet](https://github.com/vrai-lang/vrai/blob/cd26ecc94/formal/experimental/f0029/B0V1Packet.lean#L11-L103)
and [B0V1Statement](https://github.com/vrai-lang/vrai/blob/cd26ecc94/formal/experimental/f0029/B0V1Statement.lean#L23-L92)
at `cd26ecc94`, and the [strict parent](https://github.com/vrai-lang/vrai/blob/a8dd87b00/spock/crates/spock/src/certified_strict/search.rs#L78-L132)
at `a8dd87b00`. Line numbers in the table refer to those three files.

| Boundary | Packet and statement today | Required behavior for an enabled named replay |
| --- | --- | --- |
| Selection | Packet 64–85 checks continuation, observation, `SpecB0`, installed limits and alignment. Statement 59–68 binds the contract tag, plain checker, selected reading, scope and engine mode. | Parent 82–103 currently withholds this result before staging. Only a reviewed, sealed provider for the supported structure and observed named exit 12 could proceed to 104–114. Keep the existing closure and exit-11 decisions separate. Preserve #608 on the executed packet, both custody checks and the kernel eligibility obligation. Selection alone earns nothing. |
| Enabled policy | Packet 27–36 requires disabled IR. Statement 31–36 requires disabled binding. | Preserve source policy identity through `Scope.Bound`. Compare its effective Boolean with IR, translation, produced core and independent source reading. Derive the mandatory list from that Boolean in Rust, wire validation, Lean `decode` and `Observed`. Align policy by equality for recording. Preserve every other exclusion, including terminal exemptions. |
| Ordered inventory | Packet 11–14 and 34–44 use declaration sites, actions and IR request count. Statement 23–36 separates declarations from written references but allows only request slots. | Keep the IR request list unshifted. Derive the optional generated prefix from the complete bound inventory. Prove exact translated predicate order and core indices, replacing the scalar template's zero-prefix lemmas. Retain both action sites and the checked helper call graph in both production passes. |
| Verdict and projection | Packet 14–16 and 47–53 already carry both indices and project the original rows. Statement 45–57 and `B0V1Source.Matches` require `i = slot`. | Preserve result fields. Use the checked index equation below in recording. Retain slot-to-physical-failure equality, exact occurrence, name, length, finite violation, engine diagnosis and source unsafety. Check the receipt against the same binding. Projection by itself checks neither the reported count nor slot correctness. |
| Endpoint and reply | Packet 59–68 and 86–98 attach the unique produced core, row evidence and source receipt. Statement 59–92 fixes what `Certifies` entails. | Parent 115–117 accepts only the checked process reply. Use `Run.verified` for the selected contract, `Established.receipt` for recording, and the existing predicate violation report. Bind issuer, result kind, schema, packet digest, model and run to the sealed profile. Keep Rust's `Contract::Source` equality restriction for B0. |

### Exact layout and verdict to test

Let `n` count **written invariant occurrences**, duplicates included.
Let `g` be 0 when the generated inventory is empty and 1 otherwise.
For every index `i < n` require all of the following together.

* The ordered request, IR invariant, written occurrence, reference and
  translated claim lists each have length `n`. Their index is `i`.
  The IR list stores a function ID. No synthetic request is inserted.
* The generated predicate list has length `g`. It precedes the named
  predicates. The core invariant list and physical slots each have length
  `g + n`. Require `slot = c.source.index i = g + i`, the translated
  claim's slot equal to that slot, `b.slots[slot]? = some (.request i)`
  and `b.reads (.predicateFalse slot) = some (.invariant occ)` for
  `b.invariants[i]? = some occ`. Derive this from the checked binding,
  translation and core. Never take the prefix from a reply.
* For Die Hard, `b.generated` in field order contains exactly
  `(0,big,0,287,292)` and `(1,small,0,305,310)` as
  `(field,name,site,lo,hi)`. Both feed **one** generated predicate.
  Thus `n=1`, `g=1`, IR replay index 0, physical slot 1, two total slots.
  `b.deadlock = .absent` and `b.deadlock.enabled = true`.
* Require `kind=invariant`, exit 12, name `State::not_solved`, matching
  witness origin, empty cover and the seven original rows. The result
  has occurrence 0, slot 1 and `traceStates=7`. The receipt has
  `.failure (.predicateFalse 1) (.invariant occ) ss`, where `ss` is
  exactly the chronological source projection. Neither 14 distinct
  states nor six transitions is the trace length.

For a future structural claim, changing only `aligned` or deleting
`i = slot` would leave a gap. The reading would have to derive policy,
the complete generated inventory and the index equation. Its executable
layout and match checks, public verdict, certification proof and result
uniqueness proof must agree. See [B0V1Source lines 17–33 and 75–109](https://github.com/vrai-lang/vrai/blob/cd26ecc94/formal/experimental/f0029/B0V1Source.lean#L17-L109).
A fixed receipt determines the occurrence via `occ.index` and the slot via
the physical failure. The two numbers need not coincide. This is a design
constraint only. No new contract or wire version is assigned here.

## Seven proposed corruption controls

**Test design only.** These cases have no certification run or red/green
result. Expected messages below refer to `a8dd87b00` unless marked B0.
Use the production types and one mutation per assertion. Keep three
boundaries separate.

* **Positive before negative.** First require the unchanged input to
  reach the intended gate. The end-to-end target is the exact checked
  result above and strict exit 1. The predecessor's 15 and B0's 150
  demonstrate missing support only. Exit 15 at `a8dd87b00` is predicted.
  For a new guard, demonstrate the mutant is accepted without that guard
  in an isolated test baseline, then rejected with the original positive
  unchanged. For existing guards, retain the passing rejection and show
  sensitivity with the weaker assertion named below. An earlier refusal,
  compilation failure or missing proof never counts as the desired red.
* **Custody.** Follow [the resealed substitution test](https://github.com/vrai-lang/vrai/blob/a8dd87b00/spock/crates/spock/src/certified_strict/search/packet/tests.rs#L26-L45).
  Preserve the authentic parent capture. Serialize the mutated typed
  packet into fresh staging with a matching byte digest. Assert the
  specific failure, exit 150, null evidence and unchanged retained engine
  when already captured. Before dispatch, require no claim file.
* **Semantics.** Separately exercise the stated pure check with the valid
  inputs that precede it. Compare the intact case with the changed one
  directly, as in [B0V1PacketControls](https://github.com/vrai-lang/vrai/blob/cd26ecc94/formal/experimental/f0029/B0V1PacketControls.lean#L40-L95).
  These are isolated test arguments, never alternative production inputs.
  A changed staged packet will usually fail custody before any Lean check.

### 1. Deadlock identity and mandatory inventory

* Flip only `execution.program.model.deadlock` to false, leaving loaded
  IR and frozen inputs intact. `observe` must return “executed program,
  derived actions or settings differ”. Change only the staged program
  instead and `Staged.check` must return “staged packet differs from
  parent observation”. For a decoder-only test keep true and drop or
  reorder the last mandatory check. Expect “missing requests or mandatory
  checks” and independently `Observed` false for the altered inventory.
* Change only the binding from absent to explicit false. Direct `align`
  must return “unsupported behavior or additional obligations” and
  `Outcome.agrees` must be false. Separately substitute explicit **true**
  at a purported fourth entry. The effective bit still agrees. Exact
  `Scope.Bound` must fail and `Receipt.accepts` must be false. A Boolean-only
  comparison would accept the second mutation. This distinguishes a
  forged binding from an independently selected explicit-true model.

### 2. Outcome, exit and origin

Retain the invariant report and change only the child exit to 11.
`observe` must return “unsupported outcome or conflicting search exit”.
At the wire boundary, invariant with exit 11 fails “unsupported outcome or
wrong engine exit”. Reclassifying as a v2 deadlock with exit 11 while
retaining the name fails “invalid mandatory deadlock trace”. An ok/0
packet retaining trace rows fails “mixed result”. After the proposed
enabled-invariant guard is available, test a nonempty cover, empty rows,
empty name and null or foreign origin separately for “missing or foreign
trace”. The current enabled-invariant veto masks these latter checks.
A test that merely checks for any nonzero exit would miss every mix-up.

### 3. Declaration, occurrence and source site

With the same displayed name, substitute [1187,1204) for [996,1053)
in the request, shift position or occurrence, or change the IR invariant
function ID from 1 to 0. Each direct `alignOne` test must return
“declaration mismatch at request 0”. Change only the binding's written
entry 2 to 1 for “source occurrence or slot mismatch at request 0”.
Remove the next action site for `align` → “behavior mismatch”.
A name-only comparison misses the span and ordinal substitutions.
On the separate admitted B0 fixture a shifted occurrence fails at
“B0 source receipt”, as `shiftedOccurrences` demonstrates. B0's
`aligned` alone does not check that ordinal.

### 4. Generated prefix and physical slot

* Swap `[generated, request 0]` to `[request 0, generated]`, keeping both
  check identities, predicate count and request intact. A length-only
  check passes. Full `align` fails “incomplete translated inventory”
  because the head is wrong. Direct `alignOne` at slot 1 fails
  “source occurrence or slot mismatch at request 0”. Independently
  `Outcome.agrees` must reject the permutation.
* Keep the binding untouched. Change only the result's slot 1 to 0.
  `confirms` must be false against the recomputed result. Even if the
  physical failure is also changed to 0, `b.reads (.predicateFalse 0)`
  returns `some .generated`, so a receipt naming the invariant must fail.
  Test this at the second conjunct of `Receipt.accepts` with `Bound`
  still true. This catches an implementation comparing just the two
  supplied slot numbers for equality.
  Rust's general delta check alone admits **both** 0 and 1. Slot 2 is
  separately out of range and fails `accepted` with “replay does not
  identify this request and trace”.
* Drop just one range identity while keeping `g=1`. `Bound` must fail
  even though slot count and effective policy still agree. Split the
  checks into two physical slots for “incomplete translated inventory”.
  Retain a zero-prefix positive such as B0's `b0_bad` (occurrence 2,
  slot 2) to catch a constant offset of one.

### 5. Trace length, order and final state

First keep all seven rows intact and change only `traceStates` to 6
or 8 in a typed reply. Direct `accepted` must reject with “replay does
not identify this request and trace”. `confirms` must reject that summary.
An edited reply file with stale process hash stops earlier at “reply
differs from checker process”.

For each row mutation below, `Staged.check` must reject with “staged
trace differs from engine observation”. Test [validateRows](https://github.com/vrai-lang/vrai/blob/a8dd87b00/formal/experimental/f0029/RustSearch.lean#L230-L251)
separately with only the answer rows changed. Final diagnosis runs
**before** IR edge replay.

| Mutation of the chronological witness | Expected direct rejection | What a weaker check misses |
| --- | --- | --- |
| Drop row 6, or reverse all rows | “no final invariant failure” at (5,2) or (0,0) | Nonempty rows alone |
| Replace (4,3) with (5,0) | “no final invariant failure” despite a legal last edge (empty small) | Length and reachability alone |
| Replace (4,3) with (4,2) | “IR replay” because (5,2) cannot reach it in one step | Length, bounds and false final predicate alone |
| Swap the fields of row 2 to (3,2) | “IR replay” on the impossible edge from (5,0) | Correct final state alone |
| Replace the last state by (4,4) | “no final invariant failure” because generated slot 0 fails first | Checking only `big != 4` |

For fault precedence, test the diagnosis functions separately on a step
fault plus a false predicate. `Finite.diagnose` prioritizes the fault.
`enginePick` can name the predicate first. `checkReported` must withhold
the named result when source replay and engine naming disagree.

### 6. Substitution of another legal trace

Replace the witness with (0,0), (0,3), (3,0), (3,3), (5,1), (0,1),
(1,0), (1,3), (4,0). Set the proposed count to 9 and reseal. Each edge
is legal and only the final state fails. `Staged.check` must still reject
with “staged trace differs from engine observation”. To isolate value
equality from length and endpoints, also compare two nine-row test
vectors made by inserting two legal self-loops into the original trace,
both at (0,0) in one vector and both at (5,0) in the other. They agree
on length, endpoints and verdict. Compare the ordered tagged fields
directly. These vectors illustrate a weak comparator and are not claimed
Rust runs. Use the existing same-length interleaving control for an
actual captured substitution.

### 7. Helper calls, containment and process custody

* Delete one of the two `next` → `min` references from the edge proposal.
  Keep both calls in the source. `RustSearchSweep.replay` and
  `RustScalarFront.recorded` require exact map equality. Compare the maps
  directly before proof automation. An acyclicity or edge-set test alone
  loses multiplicity.
* Put a bind in an unselected arm of a typed program as in B0's `nested`
  fixture. Both continuation checks must detect it. At the parent order
  gate with matching packet and IR digests, require ineligible, no checker
  dispatch and strict 15. Independently mismatch the packet hash or
  retained executed IR digest in `check_order` for “continuation check:
  wrong executed packet” or “continuation check: wrong executed IR”.
  Direct B0 `components` must return “unsupported:
  nested action continuation (#608)”. A path-only scan misses it.
* With the other inputs intact, change the installed manifest bytes for
  `Checker::load` → “checker manifest differs from installed CLI”.
  For reply tests, hold the expected input and run fixed. With matching
  process hash but changed run, packet digest or schema, `Checker::verify`
  must return “reply identity differs”. On the versioned B0 profile,
  remove the contract for “wrong contract presence” or change it to the
  other recognized tag while retaining the process issuer for “issuing
  contract differs from checker process”. A hash-only comparison would
  accept the internally consistent reply bytes.

I checked the example transitions against the six source alternatives
and the rejection strings against the pinned code. Runtime rejection
and proof reduction for these proposed cases remain unmeasured.
