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

## Structural B1 handoff

**Source-derived proposal only.** The measured evidence ends at the Rust
observations above. Slot assignment is derived. All proof obligations,
costs and tests below are prospective. The target is the
[structural scalar design](https://github.com/vrai-lang/vrai/blob/72bde7df3/docs/research/f0029-b1-design.md#L251-L324).
Keep B0 and recording contracts fixed. A successful recording would
supply no evidence for the universal B1 construction.

### Receipt machinery and proof ownership

* **Structural origin.** Follow [B0V1Translation](https://github.com/vrai-lang/vrai/blob/cd26ecc94/formal/experimental/f0029/B0V1Translation.lean#L32-L68).
  From an independent bounded reading, construct the actual
  `Machine.Checked` and prove `Machine.produce g m = some c`.
  Discharge ordinary `Check.checkModel g m false` separately at issuance.
  Compare the packet's loaded IR by F0020 `checkLowering` against
  **that same `c.model`**. A successful lowering check alone cannot
  establish the origin of the model.
  Reuse `Evidence.complete`, `derive_complete` and `produce_complete`
  after constructing the derivation. The existing `Checked` theorems
  reach the plan. Relating that plan to the independent scalar reading
  still needs a proof for each construct.
* **Reusable with a reviewed profile.** [Inputs, admitEngine and loadInputs](https://github.com/vrai-lang/vrai/blob/cd26ecc94/formal/experimental/f0029/RustSearchInputs.lean#L20-L66)
  fix `Observed` and `Scope.Bound`. Thread the same profile through these,
  [RowEvidence and validateRows](https://github.com/vrai-lang/vrai/blob/cd26ecc94/formal/experimental/f0029/RustSearchValidation.lean#L93-L165)
  and receipt soundness. Retain `Binding.reads`, `sourceRows`, `coreRows`,
  `sameRows`, IR replay, finite checking and independent source diagnosis.
  Reuse the second-read equality and axiom check of `Run.verified` with
  a separately reviewed provider and theorem type.
* **Recording only.** `RustSearchLinks.prepare`, `Front.run`, `Tr.accept`,
  `Tr.TFull`, `alignOne` and `align` rely on the legacy route. Its sweep,
  `RustScalarFront`, `RustScalarAlign`, `RustScalarEstablished`,
  `Components.establish` and `Established.receipt` → `ReceiptFor.production`
  → `ElabUnsafe` are comparison points only. Keep those dependencies out
  of the structural issuer. Use the [compiled dependency audit](https://github.com/vrai-lang/vrai/blob/cd26ecc94/formal/experimental/f0029/B0V1Inventory.lean#L10-L70)
  to reject imports, transitive constants or owners under
  `Pipeline.Surface.Tr` and `Pipeline.Surface.Verify`.
  A failed proof or exhausted budget ends that
  attempt. No fallback to a recording proof.

### Transport and semantic gates

The cross-check uses [B0V1Packet](https://github.com/vrai-lang/vrai/blob/cd26ecc94/formal/experimental/f0029/B0V1Packet.lean#L11-L103)
and [B0V1Statement](https://github.com/vrai-lang/vrai/blob/cd26ecc94/formal/experimental/f0029/B0V1Statement.lean#L23-L92)
at `cd26ecc94`, and the [strict parent](https://github.com/vrai-lang/vrai/blob/a8dd87b00/spock/crates/spock/src/certified_strict/search.rs#L78-L132)
at `a8dd87b00`. Each row is necessary. Passing a transport check gives
no semantic credit.

| Layer | Current restriction | Required for a reviewed scalar installation |
| --- | --- | --- |
| Rust capture and dispatch | B0 `Inputs::load` refuses enabled models before capture. Parent 82–103 on the deadlock revision withholds a named failure after capture. The enabled proof plan is selection-specific. | Preserve the default-enabled bit from frozen inputs through observed IR. Select the sealed structural provider by grammar and limits, with no fixture exceptions. Permit staging a matching named exit 12 or a supported closure. Keep recheck, both `Staged.check` calls at 105 and 114, the executed-program #608 check and process identity. |
| Wire and quotation | The deadlock revision's Rust packet arm and schema exclude enabled invariant rows. B0 fixes two mandatory checks. Lean `decode` and `Observed` each constrain the combination. | Derive initialization and type checks plus deadlock iff enabled, in order, independently on both sides. Match outcome, exit, origin, nonempty chronological named trace and empty cover. Validate the sealed schema and retain capture digest and selected contract in the checked quotation. Recompute the route and compare the full second read. |
| Lean admission and production | Packet 27–44 requires `!m.deadlock`. Lines 64–98 require eligibility, observation, `SpecB0`, alignment, admission, production and validated rows. | For the scalar profile prove exact written policy identity and effective policy equality across independent source, IR, binding and produced core. Retain all other exclusions, including terminal exemptions. Check both action sites and every declaration, written reference and occurrence. Derive the core structurally and apply the independent order, lowering and replay checks. |
| Public claim | Statement 31–36 permits only request slots, no generated checks and disabled policy. Lines 45–57 and `B0V1Source.Matches` equate occurrence and slot. | A separately reviewed scalar `Layout`, `Matches` and `Verdict` must use the derived physical index below. Preserve `slot = j` for the actual failure, `occ.index = i`, name, length, finite violation, engine naming and source unsafety. Prove acceptance and result uniqueness again. |
| Issuance and reply | Packet 47–68 already projects both indices and original rows. Statement 59–92 binds ordinary acceptance, selected reading, invocation, engine-linked Scope and accepted verdict. Parent 115–117 consumes the process reply. | From `Run.verified` alone recover the checked invocation, same produced core, exact projection, `Outcome.Agrees` and source safety or unsafety. Bind the reply to the seal, issuer, packet bytes, process, model, run and exact result. Preserve Rust's B0 `Contract::Source` equality rule. Check the scalar slot independently in the parent. |

The [normalized packet](https://github.com/vrai-lang/vrai/blob/cd26ecc94/formal/experimental/f0029/RustSearchPacket.lean#L79-L88)
and [quotation](https://github.com/vrai-lang/vrai/blob/cd26ecc94/formal/experimental/f0029/RustSearchQuotation.lean#L56-L63)
alone omit wire schema and capture digest. The [design's disjoint packet,
reply and contract names](https://github.com/vrai-lang/vrai/blob/72bde7df3/docs/research/f0029-b1-design.md#L657-L689)
are proposals. Never infer the provider from a version suffix or try both
v2 decoders. Rust retains raw bytes, frozen graph, tool seal, private
events, public rendering and before/after digest checks. Lean binds the
typed data and verified projection.

**Independent admission blocker.** Even with transport repaired, the
[current Scope declaration test](https://github.com/vrai-lang/vrai/blob/cd26ecc94/formal/experimental/scope/ScopeClassify.lean#L392-L410)
excludes `min`, which takes arguments and returns an integer. The
[expression test](https://github.com/vrai-lang/vrai/blob/cd26ecc94/formal/experimental/scope/ScopeClassify.lean#L542-L563)
restricts single-segment calls to constructors and requires established
integer operands for subtraction. A scalar profile must cover free calls
and lexical operand types, preserve every older decision and prove its
own admission facts. No inference to old `InScope` is justified.

### Exact layout and verdict to test

Keep three ordered inventories. `R` contains `n` written invariant
occurrences, including duplicates. `G` contains each bounded field's
identity and site. `H = c.source.plan.generated.toList` contains the
actual generated predicates. Prove `stateBounds` yields no term for
empty `G` and exactly one field-ordered conjunction otherwise. Derive
`g = length H` from this construction. Counting fields would over-shift
the first request whenever two fields have bounds.

* For each `i < n` the written reference, resolved occurrence, Rust
  request and IR invariant list use index `i`. Each list has length `n`.
  The IR stores a function ID at that index. No synthetic request is inserted.
* [Source.checks, index and position](https://github.com/vrai-lang/vrai/blob/cd26ecc94/formal/experimental/f0029/ModelCheck.lean#L127-L134)
  give `H ++ c.source.invs` and `j = c.source.index i = g + i`.
  Generalize **both** the slot equation and body lookup in
  [RequestAgreement](https://github.com/vrai-lang/vrai/blob/cd26ecc94/formal/experimental/f0029/B0Evidence.lean#L20-L26)
  to recover the ith term at `checks[j]?`. Prove exactly `g+n` core
  predicates and physical slots with pointwise equal verdicts. Independently
  compare `Frame.slots` and `Scope.slots`, all `G` identities and every
  written occurrence, including its span.
* Require `b.slots[j]? = some (.request i)` and
  `b.reads (.predicateFalse j) = some (.invariant occ)` for
  `b.invariants[i]? = some occ`. If `j < g` only a generated failure is
  possible. For `g ≤ j < g+n` the unique inverse is `i = j-g`.
  Reject every other slot. Recompute the prefix from retained typed state
  in Rust, compare with the source inventory and check addition against
  the [32-bit wire limits](https://github.com/vrai-lang/vrai/blob/cd26ecc94/spock/crates/spock/src/certified_strict/search/checker.rs#L174-L185)
  before conversion. The current general delta test permits either
  0 or 1 and cannot establish which one applies.
* For Die Hard `G` is `(0,big,0,287,292)` then `(1,small,0,305,310)`
  as `(field,name,site,lo,hi)`. Thus `g=1`, `n=1`, `i=0`, `j=1`.
  `b.deadlock = .absent` and `b.deadlock.enabled = true`. Require
  `kind=invariant`, exit 12, name `State::not_solved`, matching origin,
  empty cover and `traceStates=7`. The receipt must be
  `.failure (.predicateFalse 1) (.invariant occ) ss` with exactly the
  seven chronological projected rows. See the [match and uniqueness
  obligations](https://github.com/vrai-lang/vrai/blob/cd26ecc94/formal/experimental/f0029/B0V1Source.lean#L17-L109).

**Named replay.** Require `replayB` at `i` on chronological IR rows,
initial membership, clean prefixes, real edges, typed final state,
defined expansion and predicates and first failure at `j`. Only `traceOf`
reverses core rows. Require `Witness.replayNamedInvC` at `j`,
`Finite.diagnose`, `Finite.accepts`, `namesSlot` and `checkReported`.
Withhold on disagreement between source replay and engine naming.
A successor exists at (4,3). This trace proves no global deadlock freedom
and says nothing about later requests. Only after verification could
strict report `certified_violation` (1) with trace digest and receipt.
Keep unrelated results stopped at failure.

**Other outcomes.** An enabled safety cover must be initialized, nonempty,
duplicate-free, correctly counted, closed and free of faults, false slots
and blocked states. Check agreement even when all predicates hold.
Preserve actual deadlocks, generated failures and arithmetic faults in
the semantics. Withhold scalar receipts for them. `Blocked.dead`,
`Blocked.translated` and `accept_deadlock` concern the separate exit-11
route. They cannot justify a named invariant violation.

## Dependency-ordered implementation estimate

Future work only. The [design estimates](https://github.com/vrai-lang/vrai/blob/72bde7df3/docs/research/f0029-b1-design.md#L737-L772)
below count additional handwritten Lean lines once per shared rule.
Gates 4–8 of that estimate are grouped here. No Die Hard-specific
translation or per-model proof is budgeted.

| Order | Required result before proceeding | Estimated lines |
| ---: | --- | ---: |
| 1 | Freeze the independent scalar reading `S` and bounds `W` for both profiles. Prove classification iff `S ∧ W`, unique first exclusion, executable costs and conservative Boolean embedding. | 600–900 |
| 2 | Prove reviewed scalar Scope catalog equivalence, exact binding and uniqueness, old-profile equality, `accepts_sound`, `FiniteClaim`, `FiniteViolation`, `receipt_sound` and `receipt_reported`. Freeze the policy and inventory interfaces. | 450–900 |
| 3 | Prove injective heterogeneous source/core encodings, singleton handling, generated conjunction, physical lookup and bounds evaluation even for out-of-range states. | 350–650 |
| 4 | In order, prove checked arithmetic, short-circuit control, lexical lets and simultaneous writes, pure calls and scheduling, then guards and n-way choice. Cover arbitrary related locals, duplicate references, untaken branches, ordered raw successors with multiplicity and equal fault bits before deduplication. | 2,100–3,900 |
| 5 | For every bounded reading construct all ten [derivation fields](https://github.com/vrai-lang/vrai/blob/cd26ecc94/formal/experimental/f0029/ModelCheck.lean#L158-L168), including unused bodies. Prove actual unique production, typed core, independent load, singleton initialization, readiness, complete request and policy alignment. | 400–800 |
| 6 | Prove fuel adequacy, both directions of path and reachability correspondence, diagnosis preservation and reflection, and `Safe(q) ↔ SourceSem.Safe(g,m) ↔ Pipeline.Safe(c.model)`. Prove two-order failure identity separately. Within `S ∧ W` prove executable success iff ordinary acceptance, with the exact produced result. | 600–1,000 |
| 7 | Join structural and packet proofs, ordinary acceptance, F0020 equality, projection, statement and dependency audit. Require fresh installed safety and named replay through the same gate, independent holdouts and the controls below. | 500–1,100 |

Total **5,000–9,250** estimated lines for the shared capability. Call
scheduling, fuel and Scope dominate uncertainty. Re-estimate after the
first generic proof at each gate. No schedule, successful recording,
producer run, lowering, packet, search termination or verifier result
may be a premise of the universal construction. Per-packet obligations
start at gate 7.

After gate 2, transport work can proceed independently against frozen
types. My rough allowance is 2–4 engineer-days for Rust capture, schema,
routing and exact reply checks plus 1–2 for paired custody fixtures,
assuming existing seals and staging suffice. This excludes Lean work,
instrumentation, review and host time. These are planning estimates,
without a measured implementation or certification runtime.

## Seven proposed corruption controls

**Test design only.** These cases have no certification run or red/green
result. Expected messages below refer to `a8dd87b00` unless marked B0.
Use the production types and one mutation per assertion. Keep three
boundaries separate. Messages from `align`, `alignOne` and the recording
sweep describe comparison tests on their own admitted fixtures. Use
the structural checks identified below for B1. In particular, the old
`Scope.Bound` already fails for this source, so it cannot discriminate
a tampered scalar binding.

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
  binding equality must fail and `Receipt.accepts` must be false. A Boolean-only
  comparison would accept the second mutation. This distinguishes a
  forged binding from an independently selected explicit-true model.
  For B1 test the effective-bit mutation at scalar packet alignment
  and the identity-only mutation at the scalar profile's exact binding
  and receipt check. Both tests start with a true, admitted binding.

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
The v2 deadlock test is specific to `a8dd87b00`. For the proposed scalar
transport, a genuine deadlock observation must stop before issuance even
with a valid exit 11 and no name. A mixed name/exit pair is bad evidence.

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
`aligned` alone does not check that ordinal. For B1 require the scalar
packet alignment to reject function or action substitutions and the
exact source layout to reject wrong declaration, ordinal or written
site. Resolve each repeated declaration by occurrence.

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
  Test this at the second conjunct of `Receipt.accepts` with the scalar
  profile's binding still valid. This catches a check that compares
  only the two supplied slot numbers for equality.
  Rust's general delta check alone admits **both** 0 and 1. Slot 2 is
  separately out of range and fails `accepted` with “replay does not
  identify this request and trace”.
* In the structural path, require the scalar layout to reject the
  swapped slots before projection. With an intact layout and only the
  reply slot changed, require both the parent recomputation and kernel
  summary equality to fail. With a changed failure too, test
  `Binding.reads` and the scalar receipt check separately.

Exercise each row below against an independently valid positive of the
same shape. Keep the graph and typed state fixed while mutating one
derived inventory. Compare directly at the indicated layer.

| Positive | One mutation | First discriminating check |
| --- | --- | --- |
| No bounds, `H=[]`, request 0 at slot 0. Also retain B0 `b0_bad` at 2 → 2. | Insert a generated head or apply a constant +1. | Structural generated-list equality rejects the head. Exact parent arithmetic rejects the shifted summary. |
| Two bounds, one conjunction, request 0 at slot 1 | Split the conjunction into two slots, or derive slot 2 from the field count. | `Source.checks` length and ordered body equality reject the split. Parent rejects 2. The recording comparison is “incomplete translated inventory”. |
| Both field identities in written order | Reverse only `G` or omit either bound, one at a time. | Profile binding and exact scalar layout reject altered `CheckId` lists. `Outcome.agrees` and the length of `H` alone may still agree. |
| Both tests in the generated term | Reverse the tests or omit one while keeping `G` intact. | Compare the constructed `stateBounds` term with the proposed generated term before evaluation. All seven observed rows satisfy both ranges, so a truth-only assertion misses this. |
| Repeated named declaration with two distinct written sites | Swap the two occurrence records. | Ordered site and index equality fails even when both predicates hold. |
| Maximum representable occurrence with zero offset | Add a prefix of one to the same boundary value. | Checked wire-width addition must reject overflow before conversion. Use a symbolic arithmetic test without allocating a list. |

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
  loses multiplicity. For B1 use the structural reference traversal
  and complete function derivation. Remove each resolution independently
  and require failure at the corresponding lookup. An empty-call
  assumption would fail the unchanged positive.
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
* For B1 keep normalized rows identical and change only the wrapper
  schema, capture digest or issuer. Reject the schema at the sealed
  decoder, the mismatched capture against retained bytes in Rust, and
  the wrong issuer at route equality. Separately substitute the quoted
  wrapper between reads. Full second-read equality must fail even when
  normalized packet equality succeeds.

I checked the example transitions against the six source alternatives
and the rejection strings against the pinned code. Runtime rejection
and proof reduction for these proposed cases remain unmeasured.
