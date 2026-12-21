# F0029 private scalar replay, Block 11 CP2

This is an unsigned experiment for #602, based on 437e7ee06. Its intended
consumer is the engine-linked strict search verifier. The Lean statement covers
named invariant violations. A separate compatibility test also exercises
the proposed transport of an enabled safe observation. No installation or
receipt writer uses these modules.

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
  written request identity, `Outcome.Agrees`, source evidence, replay,
  engine naming, violation and refutation of source safety. The slot is
  the generated prefix length (zero or one) plus the written ordinal.
  It never takes an IR or an output of the producer as a public premise.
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
* `B1V1Packet.components` computes the report from the last core state
  and checks the engine answer. `B1V1Answer.attach` preserves the exact
  IR rows, reversed core trace, chronological source projection and
  length. `validate` compares the entire proposed report and runs
  `Surface.Check.checkModel` on the original input. `Checked.source`
  projects the source statement for the same answer. The module fixes
  `vrai.b1-source/1`. There is no profile argument or retry.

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
All three positive full validators passed at runtime. Direct kernel
reduction of full validation stopped at the ordinary checker. A separate
reduction of that checker alone also got stuck. The worklist proof of
ordinary acceptance remains open here. No execution supplies that proof.

`B1V1Controls` rejects the wrong ordinal and physical slot, swaps of
repeated uses (including a copied-span graph mutation), both directions
of absent versus explicit true, and a substituted bind via #608 in the
kernel. Runtime controls exercise 29 observation, site, inventory, row
and name mutations plus two crossed reports. The copied graph is used
only to test binding.

## Full typed wrapper and shared boundary

`B1V1Wrapper` quotes one `Wrapper` on each read. This includes every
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
no custody. Exact JSON shape, lossless decoding, byte identity, digest
recomputation, executed-program binding and rereading an installed
packet still belong to the shared boundary and parent. There is no
claim of closure, combined deployment, issuance, signature or independent
review here.

## Reserved B1 transport cases

The private matrix uses one pair of unfrozen /3 envelopes. The retained
preflight determines the expected route. Both envelopes must assert its
contract. No value in a packet, reply or process report can select an
issuer. The Lean provider stays pinned to `vrai.b1-source/1`.

The live blocker at 06c4181fd is in `certified_strict/search.rs`
(lines 31 to 38 and 73 to 75). For an unlisted enabled model,
`needs_cover` returns false before the child starts, setting
`VRAI_CAPTURE_NO_COVER`. In `search/observe.rs` (lines 126 to 129),
a successful run on that path must have no cover. Selecting B1 at
that point cannot recover the rows.

The intended parent must seal the Lean classification of the original
graph and invocation with installation pins, limits, validated IR,
model, policy, nonce and ordered layout before deciding whether to
retain a cover. It must bind the executed IR digest, observed mode,
model, nonce and outcome to that decision, then enforce #608 before
provider dispatch. The kernel must recompute against the retained
capture and module-pinned provider. Rust retains exact bytes. No model
allowlist or second search is needed in this design.

`B1V1Reservation` runs the existing Lean admission function and checks
the independent Rust lowering, enabled policy, layout and #608. Its
positive projection feeds the pinned test types in `reservation.py`.
There is no second grammar. The new impl-first Rotor uses a helper
declared later. Its two bounds share a single generated predicate.
The test reserved the cover before one ordinary VM search. The existing
violations use their earlier observations and Lean diagnoses offline.

| Observation | Exit | Generated predicates | Written slots | Evidence |
|---|---:|---:|---|---|
| Rotor | 0 | 1 | 1, 2, 3 | (0,0), (1,1), (2,2) in order |
| Meter | 12 | 0 | 0, 1, 2 | Three rows, occurrence 1 |
| Die Hard | 12 | 1 | 1 | Seven rows, occurrence 0 |

The tests cross the executed program with the independent lowering and
compare the inventory, files, VM settings, ordered sites, outcome and
rows. Swapping repeated requests with the same declaration span fails
on the ordinal. Other controls change only policy, replace all three
issuer assertions together, reuse a stale preflight, or substitute
the executed digest, mode, model, nonce, continuation flag, exit or
physical slot. The unreserved enabled case loses its cover plan and an
empty successful cover fails binding.

The reservation switch, installation and limits, invocation metadata,
identities, hashes and transport envelopes are test inputs. Run labels
are diagnostic, with the older labels hashed for the fixture nonce.
The ordinary VM supplied the rows. These checks do not execute the
strict parent or establish a sealed preflight, a safe Lean verdict or
a receipt.

## Reproduction

Use the Block 10 production and start libraries (including its pinned
start overlay), a separate merged base library and a fresh output copy.
The local justfile's `captures` takes the accepted tool directory and a
fresh captures directory under that output. `replay-base`, `scheduled`
and `packet` take the lane guard, Lean executable, base and output, in
order. `freeze` takes the OPS-96 output root and this output. Block 10's
`retained` uses a separate copy of the Block 1 replay library.

The author ran captures and freeze via just and the individual guarded
Lean commands of the probe recipe with warnings as errors. The OPS-96
manifest matched byte for byte. No changes outside Block 11. Selected
axiom checks reported only propext, Classical.choice and Quot.sound.
Full dependency and installed evidence audits remain separate. The
shared compatibility check used the integration justfile’s `matrix`
recipe at 06c4181fd.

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
observations.

| Final incremental checks | Modules | Wall seconds | Largest process MiB |
|---|---:|---:|---:|
| Generic proof and validation | 8 | 3.60 | 976 |
| Applications and controls | 6 | 12.25 | 1579 |
| Earlier replay and audit rerun | 3 | 7.42 | 1451 |
| Reservation projection | 1 | 0.64 | 1000 |
