# F0029 private scalar replay, Block 11 CP4

This is an unsigned experiment for #602, based on 437e7ee06. Its intended
consumer is the engine-linked strict search verifier. The private Lean statement
covers named invariant violations and safety by closure. The kernel
verifies both answers on typed fixtures. The shared driver, installation
and receipt writer remain unchanged.

## What a successful check entails

* `B1V1Binding` defines `Bound` by projecting the complete layout from
  `V1.classify`. Only lexical resolution sees the schedule. The graph,
  invocation, declarations, model entries, policy and sites stay in
  original order. `Bound.unique` fixes every site as well as the binding.
  `Bound.identity` recovers the written policy and restored entries.
* `B1V1Admission.select` uses `classify_iff` and `Production.starts` to
  obtain the actual produced core, readiness, enabled policy, crossing
  and `Agreement` on that input. `Admission.unique` rules out another
  core. The old textual scope appears in the regression comparison only.
* `B1V1Named.required` keeps the independent #608 refusal, the fixed
  comparison with emitted-depth fuel and pointwise `ModelEquiv`, and
  `Named.four` on one chronological trace. Its translated arm checks
  final expansion explicitly. Each other arm checks its own result.
  The source row conversion remains `RustSearch.sourceRows`.
* `B1V1Statement.Certifies` (namespace `B1.V1.Scheduled`) is a private
  public-data statement. It requires ordinary acceptance of the same
  original graph, engine mode, the scalar binding, exact physical and
  written request identity and `Outcome.Agrees`. A named failure has
  chronological replay, engine naming, a violation and refutation of
  source safety. Its slot is the generated prefix length (zero or one)
  plus the written ordinal. A cover has the reported size, contains
  every reachable state, and establishes source safety. Extra unreachable
  members are allowed. Neither arm takes an IR or producer output as a
  public premise. `Certifies.layout_unique` fixes the complete layout
  across witnesses for the same graph and invocation, even with
  different source rows. When the rows also agree, `Certifies.unique`
  fixes the issuer, complete layout and report.
  The final engine diagnosis fixes the physical slot. Subtracting the
  common generated prefix fixes the ordinal, and lookup fixes the name.
  Safe and violating reports are incompatible. Different row lists
  need not determine the same count or diagnosis.
* `B1V1Inventory` checks the model and its span, the record and typed
  fields, both actions and their indices, the entire function table
  (including unused methods), then the ordered request list and each
  target. Action and function spans come from the executed IR. Request
  position and occurrence are source list indices. The declaration span
  in the key and the expression and path spans in the layout are distinct.
  The first Die Hard probe failed an empty-constant-table check. Its
  lowered IR interns range endpoints 0, 5 and 3. The check now verifies
  both references on each range, literal values, names, integer types,
  empty locals and the distinct endpoint count. A changed endpoint fails.
* `B1V1Packet.components` requires strict identity, enabled policy,
  continuation eligibility and inventory before accepting an answer.
  Both arms retain the pointwise lowering comparison. For exit 12 the
  origin must equal the invocation. `B1V1Answer.attach` applies
  `RowAdapter.bridge` to the very same scheduled replay, aligned IR
  rows, reversed core trace and chronological source projection.
  Exit 0 requires absent origin, no trace and no failure name.
  `Cover.checked` checks the exact supplied rows, including distinctness
  and count. Only the finite index sorts a projection and proves
  permutation. Independent source closure and safety use the original
  order. Exit 11 is outside both arms.

The reviewed `Cover.coreCheck` decides both equality of the tree
contents with the ordered projection and permutation of the original
data. `largeIndex` reduces both comparisons for 24 reversed integers.
This isolates the index check. It measures neither a whole closure
nor a performance threshold.

## Two reads and their proof

Both reads use the full `matrix-packet.json` files saved by the
compatibility test. `B1V1Matrix` checks the pinned contract and schema
explicitly and round-trips the complete JSON value through the existing
`Wire` type with the contract field restored. It checks VM settings and
exclusive answer shapes and uses the shared lossless row reader.
`quoteWrapper` takes an independent identity and reads the JSON text
on each expansion. `Matrix.lossless` proves that
a successful read retains the complete text and decoded projections,
matches the pin and carries components for the derived layout.
Each read independently proposes the report. `B1V1Recheck` recomputes
the full components for the first read by kernel reduction.
`B1V1Verify` reads the files again and applies `b1_ordinary` to the
second graph and selected model. This proves
`Surface.Check.checkModel` success by using `B1Feas.worklist` on the
checker's own references. The runtime `validate` path is excluded from
the proof audit.

`Kernel.establish` takes the first confirmation, full second-to-first
equality and ordinary acceptance on that second input. It yields
`Verified`, including the same packet, report, issuer, identity, exit,
row mapping and source certificate. `Run.verified` closes all three
premises for each pair. `Run.reports` fixes the exact diagnoses and
count. `Run.outcomes` refutes source safety for Die Hard and Meter
and establishes it for Rotor on their second-read graphs.
The fixture identities in `B1V1Pins` were computed independently from
the original source bytes, sorted-key graph and validated constant
table, fixed settings, test tool label and run labels. Neither packet
supplies an expected identity. Changing the run in both identity
copies passed the earlier self-comparison. The same coherent edit
now fails against the Rotor pin. Adding only JSON whitespace preserves
the decoded wrapper but fails the full second-read equality.
Missing fields, extra envelope members, wrong schema and wrong contracts
also fail. Duplicate contract keys fail at the Lean JSON parser before
the value round-trip. A value round-trip alone cannot detect duplicate
keys or establish byte identity.

`B1V1GateControls` recomputes proposals on two fresh reads of a
reversed Rotor cover. Both original and reversed orders verify on
their own. Crossing either pair fails despite equal reports and test
digests. A well-formed capture-only substitution passes individual
confirmation but fails equality. Reporting four entries against the
original three rows fails the cover check. Other controls cross exits,
origins, reports and parent identity, reject nested continuations on
both arms, and retain the final expansion conflict. Six malformed
fixture cases check mixed answer data and exit 11 before projection.

## Observations and limits

Ordinary one-worker VM captures with the OPS-96 tools produced the
following results. `observations.py` checks the executed IR, engine and
public outcome variants, names, rows, settings, model and files. The
inventory export reproduces the ordinary graph after removing its
inventory. All five IR, row and settings files matched across two runs.

| Input | Engine exit | Rows | Distinct | Typed component |
|---|---:|---:|---:|---|
| Unchanged Die Hard | 12 | 7 | 14 | State::not_solved, occurrence 0, slot 1 |
| Original impl-first Meter | 12 | 3 | 3 | Meter::limit, occurrence 1, slot 1 |
| False and stuck | 12 | 2 | 2 | S::inv, occurrence 0, slot 0 |
| Named accusation with expansion fault | 12 | 1 | 1 | No final invariant diagnosis |
| Deadlock alone | 11 | 2 | 2 | No named result, relabelled trace also refused |

Meter has requests stable, limit, stable, an unused method, and a free
helper declared after the impl. The old scope rejects it. The new path
accepts its actual failing occurrence and rejects the first occurrence.
The two stuck cases have zero successors. The conflict case has a
successor error. The original translated replay by itself passes that
conflict in the retained controls.

`seven`, `three`, `falseAndStuck`, `finalStates` and `refused` reduce in
the kernel. `project` gives the conditional source statement.
All three positive validators passed at runtime. Direct reduction
of the ordinary checker got stuck in the earlier experiment. The
separate worklist proof above closes the two named matrix cases and
Rotor. The simultaneous false-and-stuck probe remains a component test.

`B1V1Controls` rejects the wrong ordinal and physical slot, swaps of
repeated uses (including a copied-span graph mutation), both directions
of absent versus explicit true, and a substituted bind via #608 in the
kernel. Runtime controls exercise 29 observation, site, inventory, row
and name mutations plus two crossed reports. The copied graph is used
only to test binding.

## Full typed wrapper and shared boundary

Each `WireRead` holds the original JSON string and a `Wrapper` with every
`Retained` field (schema, capture digest, issuer, VM settings, file list,
model span and exported inventory), the entire typed packet and the
computed report. `Paired` requires equality of the **whole** second
wrapper with the first and component validation of the first.
`Paired.source` uses that equality and ordinary acceptance on the second
input to recover the public statement. The installation still has to
supply the expected identity and issuer independently.

`B1V1WrapperControls` reads the Die Hard observation files afresh for
each quotation. Two clean reads agree by kernel equality. Three further
reads change only the schema, issuer or capture before quotation.
`edits` identifies the exact single update and `outerOnly` proves the
old packet/result pair stays equal on all three. Schema and issuer
substitutions already fail individual validation. A different valid
64-digit capture passes individual validation, including the ordinary
checker at runtime. `refusedOuter` proves all three fail the paired gate.

The interface target is the single `vrai.rust-search/3` and
`vrai.rust-search-claim/3` reservation on `codex/p1-combined`.
At 00b3cefaa the contract enum omitted B1 on both sides. The packet
also inherited the enabled-policy restriction to ok or deadlock from
2db55beb7. The B0 route requires disabled deadlock and slot equal to
occurrence. Its issuer cannot serve as a substitute.

Integration's experimental matrix at 06c4181fd reserves
`vrai.b1-source/1` separately and permits an enabled named result.
The independent predicate count in that matrix corresponds to
`Layout.delta`, the number of generated predicates, even when multiple
range checks share slot zero. Request occurrence and setting position
both stay at the written ordinal. The issuer is fixed here by the
module. The B0 checks and live dispatch are unchanged. The matrix
recipe passed all 20 tests, including its eight reservation cases.
This is compatibility evidence on fixtures. The shared Lean adapter
still lacks a B1 issuer and enabled named payload path. It would need
to retain the fields above before generic decoding drops them.
The tests use the pinned fixture encoder and comparator. This directory
adds no production codec or new schema.

The VM supplied the actual program, sites, files, original graph,
inventory, rows, result and settings. There was no sealed strict packet.
`B1V1Fixtures` supplies test strict options, envelope, digest markers,
nonce, identity copies, origin and mandatory list, and builds typed
request keys from observed declaration locations. These fixtures prove
no custody. The isolated reader checks the fixture envelope. Byte
custody, digest recomputation, executed-program binding and rereading
an installed packet still belong to the shared boundary and parent. There is no
claim of combined deployment, issuance, signature or independent review
here.

## Reserved B1 transport cases

The private matrix uses one pair of unfrozen /3 envelopes. Preflight
reserves evidence only. The installation pins the provider. Both
envelopes must assert its contract. No value in a packet, reply or
process report can select an issuer. The Lean provider stays pinned to
`vrai.b1-source/1`.

The live blocker at 06c4181fd is in `certified_strict/search.rs`
(lines 31 to 38 and 73 to 75). For an unlisted enabled model,
`needs_cover` returns false before the child starts, setting
`VRAI_CAPTURE_NO_COVER`. In `search/observe.rs` (lines 126 to 129),
a successful run on that path must have no cover. Selecting B1 at
that point cannot recover the rows.

The intended parent serializes the retained decoded graph and invocation
deterministically. It uses the sealed classifier and limits once, with
no additional file reads. The parent keeps the independent validated
IR, model, installation and nonce. It freezes the cover decision with
those inputs before launch. After the child returns, the parent checks
the executed IR digest, observed mode, model, nonce and outcome, then
enforces #608 before provider dispatch. Rust retains the exact bytes.
A failure or missing cover ends the attempt. No search retry, model
allowlist or alternate provider is permitted.

`B1V1Reservation.preflight` is pure. Its only input is deterministic
serialization of the source graph, selected model and ordered options.
The fixture loader reads each exported graph once outside this function.
The classifier uses `V1.classify` with its existing limits. It returns
source facts, with no issuer or program. The separate parent fixture
uses the independent lowering and caches the matrix's `needs_cover`
result in the immutable `Frozen` value. Launch and observation use that
same bit. Decoded IR digests sort object keys because the independent
export and VM write fields in different orders. Array order and the
actual envelope bytes stay exact.

The impl-first Rotor uses a helper declared later. Its two bounds share
one generated predicate. The corrected tests replayed the saved output
of the single ordinary Rotor search and three earlier runs. No child
was rerun to recover evidence. The two named diagnoses come from
`B1V1KernelTests` on the existing observations.

| Observation | Exit | Generated predicates | Written slots | Evidence |
|---|---:|---:|---|---|
| Rotor | 0 | 1 | 1, 2, 3 | (0,0), (1,1), (2,2) in order |
| Meter | 12 | 0 | 0, 1, 2 | Three rows, occurrence 1 |
| Die Hard | 12 | 1 | 1 | Seven rows, occurrence 0 |
| Deadlock alone | 11 | 0 | 0 | Two rows, withheld before the provider |

### Sequencing controls

* A crossed Meter lowering next to the Rotor graph made the earlier
  preflight reject Rotor. The source-only preflight now succeeds in
  that directory. The parent then rejects the wrong model. A diagnostic
  run counted one parent plan per capture and one cover computation
  per immutable ticket, including five separate control tickets.
* Both directions of environment and cover-plan disagreement fail.
  An enabled success with missing cover fails. Stale installation,
  limits, graph, invocation, nonce and validated IR fail binding.
  Execution changes to IR, policy, model, nonce, continuation or exit
  also fail. The matrix checks settings, files, inventory, sites, slots,
  rows and outcome. An ordinal swap with repeated declaration spans
  fails, as does a joint issuer substitution across both envelopes and
  the process report.
* B1 exit 11 gives zero provider attempts in the dispatch fixture.
  It cannot fall back to recording or deadlock replay. Only a separate
  synthetic `halt` fixture with the independent graph pin from
  `search/checker.rs` reaches the deadlock boundary. Wrong names,
  missing pins and foreign graphs also give zero attempts.
* `B1V1Recheck` quotes the three retained matrix packets without any
  preflight answer. Each full confirmation checks the issuer, reclassifies
  the original input and validates the answer. An ineligible graph,
  wrong issuer or reversed repeated requests fail.

The reservation switch, installation and limits, invocation metadata,
identities, hashes and transport envelopes are test inputs. Run labels
are diagnostic, with the older labels hashed for the fixture nonce.
The ordinary VM supplied the rows. The two Lean quotations establish
equality of the retained text and typed data. Parsing happens before
quotation. The kernel checks the typed components independently.
The kernel does not prove either input came from a sealed process.
The shared strict parent must reject duplicate raw keys, own byte
custody and bind the executed program, sealed preflight and reply.
The matrix compares its reply in memory. Lean recomputes the report
from the saved packet and has no installed packet or reply reader.

## Reproduction

Use the Block 10 production and start libraries (including its pinned
start overlay), a separate merged base library and a fresh output copy.
The local justfile's `captures` takes the accepted tool directory and a
fresh captures directory under that output. Use `replay-base`,
`scheduled`, `bridges` and `packet` in order. Each takes the lane guard,
Lean executable, base library path and output. `bridges` extracts the
reviewed row and violation modules from 14db4ff9b and the safe cover
module from 74f986d52. All 17 extracted source files match their pins
byte for byte. `freeze` takes the OPS-96 output root
and this output. Block 10's `retained` uses a separate copy of the Block 1 replay
library.

For the separate reservation test, use absolute arguments and the same
output after `packet`. Run `inventory-example` with the cargo guard and
a private target directory to build the existing Rust example. Run
`reservation-inputs` with the tool directory, the resulting
`debug/examples/contract_inventory` executable and output. Next use
`reservation-plan` with the same arguments as `packet`, then
`reservation-base` with the output to extract the pinned matrix.
`reservation` takes the tools, output and optional mode. Use `observe`
once for the ordinary child. Its exclusive start marker prevents a
retry. Subsequent checks use the default `check` mode on the saved
observations. Run `reservation-recheck` with the same arguments as
`packet` after the matrix retains its packet fixtures.

Finish with `kernel` using the same four arguments. It imports only
the worklist tactic module from c8fb88c6a alongside the local `B1Work`.
The proofs, controls and audit have separate roots. The audit checks
both constant and import closure for the recording translator and
verification modules, requires the scheduled production, replay,
coverage and ordinary proof dependencies, and excludes sample controls
from the proof. All seven walks passed. `Run.verified` reached 23,050
constants and 2,565 modules. Only `propext`, `Classical.choice` and
`Quot.sound` occurred as axioms.

The author reused the saved VM observations and byte-compared all
three packet fixtures. The matrix ran in check mode. The OPS-96 freeze
matched byte for byte. A nested recipe invocation could not open the
lane lock in the author sandbox. Running the individual commands through
the same lane guard with warnings as errors succeeded. Measurements
include process startup on an isolated output over the earlier proof
library. All 46 listed modules were rebuilt. The measurements exclude
VM search, installation and external review.

| Guarded checks | Modules | Wall seconds | Largest process MiB |
|---|---:|---:|---:|
| Replay prerequisites | 5 | 3.03 | 970 |
| Unmodified pinned bridges | 17 | 6.69 | 978 |
| Generic proof and validation | 9 | 4.09 | 979 |
| Scheduled and packet regressions | 6 | 11.97 | 1582 |
| Reservation and first reads | 4 | 4.30 | 1540 |
| Worklist and tactic | 2 | 3.26 | 422 |
| Ordinary proofs and second reads | 1 | 12.32 | 1621 |
| Paired controls | 1 | 3.90 | 1557 |
| Kernel dependency audit | 1 | 9.04 | 1364 |
